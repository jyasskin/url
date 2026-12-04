import URL.Proofs.SerializerDefs

/-!
# ASCII Preservation Proofs for WHATWG Host & URL Serializers

Under Option B, every serializer in `URL.Proofs.SerializerDefs` returns `Infra.ASCIIString`
by construction (with zero `URLInvariant` or `HostInvariant` preconditions required):
- `ipv4Serializer_isASCII`
- `ipv6Serializer_isASCII`
- `hostSerializer_isASCII`
- `urlPathSerializer_isASCII`
- `urlSerializer_isASCII`
-/

namespace URL

theorem ipv4Serializer_isASCII (address : UInt32) :
    isASCIIString (ipv4Serializer address).val = true :=
  (ipv4Serializer address).valid

theorem ipv6Serializer_isASCII (pieces : List UInt16) :
    isASCIIString (ipv6Serializer pieces).val = true :=
  (ipv6Serializer pieces).valid

theorem hostSerializer_isASCII (h : Host) :
    isASCIIString (hostSerializer h).val = true :=
  (hostSerializer h).valid

theorem urlPathSerializer_isASCII (u : URLRecord) :
    isASCIIString (urlPathSerializer u).val = true :=
  (urlPathSerializer u).valid

theorem urlSerializer_isASCII (u : URLRecord) (excludeScheme excludeFragment : Bool) :
    isASCIIString (urlSerializer u excludeScheme excludeFragment).val = true :=
  (urlSerializer u excludeScheme excludeFragment).valid

end URL
