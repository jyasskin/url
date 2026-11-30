namespace URL

/-- Host representation as defined in the WHATWG URL Standard (§3). -/
inductive Host where
  | domain (value : String)
  | ipv4 (value : UInt32)
  | ipv6 (pieces : List UInt16)
  | opaque (value : String)
  | empty
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Path representation as defined in the WHATWG URL Standard (§4.1):
    either an opaque single string or a list of segments. -/
inductive URLPath where
  | opaque (segment : String)
  | list (segments : List String)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- URL record as defined in the WHATWG URL Standard (§4.1). -/
structure URLRecord where
  scheme : String := ""
  username : String := ""
  password : String := ""
  host : Option Host := none
  port : Option UInt16 := none
  path : URLPath := .list []
  query : Option String := none
  fragment : Option String := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Abstract IDNA ToASCII function (`domain` -> `beStrict` -> `Option String`). -/
abbrev ToASCIIFn := String → Bool → Option String

/-- Abstract Encoding Standard encoder used for URL query serialization. -/
abbrev QueryEncodeFn := Bool → String → String

end URL
