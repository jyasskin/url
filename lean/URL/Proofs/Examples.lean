import URL
import URL.Proofs.Counterexamples

/-!
# Verification of All `url/url.bs` Example Tables

Non-`module` executable `#eval` consumer checking every example table in `url/url.bs`
against the pure-Lean WHATWG URL + UTS #46 (Unicode 18.0.0) implementation:
1. Host parsing example table (`url/url.bs:705-758`)
2. URL parsing example table (`url/url.bs:1687-1808`, all 22 rows)
3. URL components example table (`url/url.bs:1901-1949`, all 4 rows)
4. Starts-with-a-Windows-drive-letter example table (`url/url.bs:2040-2055`, all 3 rows)
-/

namespace URL.Proofs

open URL

-- `URLRecord` intentionally omits `DecidableEq` in the generated spec; keep structural equality local to this example check.
deriving instance DecidableEq for URLRecord

private def hostRoundtrip (inp : String) (isOpaque : Bool) : Option String :=
  (hostParser_patched inp isOpaque).value.map (fun h => (hostSerializer h).val)

private def urlTestResult (inp : String) (baseStr : Option String := none) : Bool × Option String :=
  let baseOpt := baseStr.bind fun bs => (basicURLParser_patched utf8QueryEncoder bs none).value
  let res := basicURLParser_patched utf8QueryEncoder inp baseOpt
  (res.errors.isEmpty, res.value.map (fun u => (urlSerializer u false false).val))

private def checkEq {α : Type} [DecidableEq α] [Repr α]
    (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"{label}: expected {repr expected}, got {repr actual}"

/-! ## Table 1: Host Parsing (`url/url.bs:705-758`) -/

#eval (do
  checkEq "host1" (hostParser_patched "EXAMPLE.COM" false)
    ⟨some (.domain ⟨⟨"example.com", by decide⟩, by decide⟩), []⟩
  checkEq "host1-rt-f" (hostRoundtrip "EXAMPLE.COM" false) (some "example.com")
  checkEq "host1-rt-t" (hostRoundtrip "EXAMPLE.COM" true) (some "EXAMPLE.COM")
  checkEq "host2" (hostParser_patched "example%2Ecom" false)
    ⟨some (.domain ⟨⟨"example.com", by decide⟩, by decide⟩), [.domainPercentEncoded]⟩
  checkEq "host2-rt-f" (hostRoundtrip "example%2Ecom" false) (some "example.com")
  checkEq "host2-rt-t" (hostRoundtrip "example%2Ecom" true) (some "example%2Ecom")
  checkEq "host3" (hostParser_patched "faß.example" false)
    ⟨some (.domain ⟨⟨"xn--fa-hia.example", by decide⟩, by decide⟩), []⟩
  checkEq "host3-rt-f" (hostRoundtrip "faß.example" false) (some "xn--fa-hia.example")
  checkEq "host3-rt-t" (hostRoundtrip "faß.example" true) (some "fa%C3%9F.example")
  checkEq "host4" (hostParser_patched "0" false) ⟨some (.ipv4Address 0), [.ipv4TooFewParts]⟩
  checkEq "host4-rt-f" (hostRoundtrip "0" false) (some "0.0.0.0")
  checkEq "host4-rt-t" (hostRoundtrip "0" true) (some "0")
  checkEq "host5-rt-f" (hostRoundtrip "%30" false) (some "0.0.0.0")
  checkEq "host5-rt-t" (hostRoundtrip "%30" true) (some "%30")
  checkEq "host6-rt-f" (hostRoundtrip "0x" false) (some "0.0.0.0")
  checkEq "host6-rt-t" (hostRoundtrip "0x" true) (some "0x")
  checkEq "host7" (hostParser_patched "0xffffffff" false)
    ⟨some (.ipv4Address 0xffffffff), [.ipv4TooFewParts, .ipv4NonDecimalPart, .ipv4OutOfRangePart]⟩
  checkEq "host7-rt-f" (hostRoundtrip "0xffffffff" false) (some "255.255.255.255")
  checkEq "host7-rt-t" (hostRoundtrip "0xffffffff" true) (some "0xffffffff")
  checkEq "host8" (hostParser_patched "[0:0::1]" false)
    ⟨some (.ipv6Address [0, 0, 0, 0, 0, 0, 0, 1]), []⟩
  checkEq "host8-rt-f" (hostRoundtrip "[0:0::1]" false) (some "[::1]")
  checkEq "host8-rt-t" (hostRoundtrip "[0:0::1]" true) (some "[::1]")
  checkEq "host9-f" (hostParser_patched "[0:0::1%5D" false).value none
  checkEq "host9-t" (hostParser_patched "[0:0::1%5D" true).value none
  checkEq "host10-f" (hostParser_patched "[0:0::%31]" false).value none
  checkEq "host10-t" (hostParser_patched "[0:0::%31]" true).value none
  checkEq "host11-f" (hostParser_patched "09" false).value none
  checkEq "host11-rt-t" (hostRoundtrip "09" true) (some "09")
  checkEq "host12-f" (hostParser_patched "example.255" false).value none
  checkEq "host12-rt-t" (hostRoundtrip "example.255" true) (some "example.255")
  checkEq "host13-f" (hostParser_patched "example^example" false).value none
  checkEq "host13-t" (hostParser_patched "example^example" true).value none
  : IO Unit)

/-! ## Table 2: URL Parsing (`url/url.bs:1687-1808`, all 22 rows) -/

#eval (do
  checkEq "url1" (urlTestResult "https:example.org" none) (false, some "https://example.org/")
  checkEq "url2" (urlTestResult "https://////example.com///" none) (false, some "https://example.com///")
  checkEq "url3" (urlTestResult "https://example.com/././foo" none) (true, some "https://example.com/foo")
  checkEq "url4" (urlTestResult "hello:world" (some "https://example.com/")) (true, some "hello:world")
  checkEq "url5" (urlTestResult "https:example.org" (some "https://example.com/")) (false, some "https://example.com/example.org")
  checkEq "url6" (urlTestResult "\\example\\..\\demo/.\\" (some "https://example.com/")) (false, some "https://example.com/demo/")
  checkEq "url7" (urlTestResult "example" (some "https://example.com/demo")) (true, some "https://example.com/example")
  checkEq "url8" (urlTestResult "file:///C|/demo" none) (false, some "file:///C:/demo")
  checkEq "url9" (urlTestResult ".." (some "file:///C:/demo")) (true, some "file:///C:/")
  checkEq "url10" (urlTestResult "file://localhost/" none) (true, some "file:///")
  checkEq "url11" (urlTestResult "file://loc%61lhost/" none) (false, some "file:///")
  checkEq "url12" (urlTestResult "https://user:password@example.org/" none) (false, some "https://user:password@example.org/")
  checkEq "url13" (urlTestResult "https://example.org/foo bar" none) (false, some "https://example.org/foo%20bar")
  checkEq "url14" (urlTestResult "https://EXAMPLE.com/../x" none) (true, some "https://example.com/x")
  checkEq "url15" (urlTestResult "https://ex ample.org/" none) (false, none)
  checkEq "url16" (urlTestResult "example" none) (false, none)
  checkEq "url17" (urlTestResult "https://example.com:demo" none) (false, none)
  checkEq "url18" (urlTestResult "http://[www.example.com]/" none) (false, none)
  checkEq "url19" (urlTestResult "https://example.org//" none) (true, some "https://example.org//")
  checkEq "url20" (urlTestResult "https://example.com/[]?[]#[]" none) (false, some "https://example.com/[]?[]#[]")
  checkEq "url21" (urlTestResult "https://example/%?%#%" none) (false, some "https://example/%?%#%")
  checkEq "url22" (urlTestResult "https://example/%25?%25#%25" none) (true, some "https://example/%25?%25#%25")
  : IO Unit)

/-! ## Table 3: URL Components (`url/url.bs:1901-1949`, all 4 rows) -/

#eval (do
  checkEq "comp1" (basicURLParser_patched utf8QueryEncoder "https://example.com/" none)
    ⟨some {
      scheme := ⟨"https", by decide⟩, host := some (.domain ⟨⟨"example.com", by decide⟩, by decide⟩),
      path := .list [Infra.ASCIIString.empty] }, []⟩
  checkEq "comp2" (basicURLParser_patched utf8QueryEncoder "https://localhost:8000/search?q=text#hello" none)
    ⟨some {
      scheme := ⟨"https", by decide⟩, host := some (.domain ⟨⟨"localhost", by decide⟩, by decide⟩), port := some 8000,
      path := .list [⟨"search", by decide⟩], query := some ⟨"q=text", by decide⟩, fragment := some ⟨"hello", by decide⟩ }, []⟩
  checkEq "comp3" (basicURLParser_patched utf8QueryEncoder "urn:isbn:9780307476463" none)
    ⟨some { scheme := ⟨"urn", by decide⟩, path := URLPath.opaque ⟨"isbn:9780307476463", by decide⟩ }, []⟩
  checkEq "comp4" (basicURLParser_patched utf8QueryEncoder "file:///ada/Analytical%20Engine/README.md" none)
    ⟨some {
      scheme := asciiFile, host := some .empty,
      path := .list [⟨"ada", by decide⟩, ⟨"Analytical%20Engine", by decide⟩, ⟨"README.md", by decide⟩] }, []⟩
  : IO Unit)

/-! ## Table 4: Windows Drive Letter Start (`url/url.bs:2040-2055`, all 3 rows) -/

example : startsWithWindowsDriveLetter "c:" = true := by decide
example : startsWithWindowsDriveLetter "c:/" = true := by decide
example : startsWithWindowsDriveLetter "c:a" = false := by decide

end URL.Proofs
