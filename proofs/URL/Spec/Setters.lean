import URL.Spec.Parser

/-!
# WHATWG `URL` Helpers & Attribute Setters (`URL/Spec/Setters.lean`)

Pure normative definitions matching `url.bs` lines 2013-2015 (`cannot have a username/password/port`),
3160-3172 (`set the username`, `set the password`), and 3784-4025 (all 10 `URL` interface
attribute setters).
-/

namespace URL

-- #region cannot-have-username-password-port
/-- `url.bs` lines 2013-2015: a `url` cannot have a username/password/port if its
    `host` is null or the empty string, or its `scheme` is `"file"`. -/
def cannotHaveUsernamePasswordPort (u : URLRecord) : Bool :=
  u.host.isNone || u.host == some .empty || u.scheme == "file"
-- #endregion cannot-have-username-password-port

-- #region set-the-username
/-- `url.bs` lines 3160-3165: `set the username`. -/
def setUsername (u : URLRecord) (username : String) : URLRecord :=
  { u with username := utf8PercentEncode username inUserinfoEncodeSet }
-- #endregion set-the-username

-- #region set-the-password
/-- `url.bs` lines 3167-3172: `set the password`. -/
def setPassword (u : URLRecord) (password : String) : URLRecord :=
  { u with password := utf8PercentEncode password inUserinfoEncodeSet }
-- #endregion set-the-password

/-- Strip at most one leading `ch` using `String.toList`. -/
def stripLeadingPrefixChar (ch : Char) (s : String) : String :=
  match s.toList with
  | c :: rest => if c == ch then String.ofList rest else s
  | [] => s

/-- Whether `setter` is one of the 10 supported WHATWG `URL` attribute setters. -/
def isKnownURLSetter : String → Bool
  | "protocol" | "username" | "password" | "host" | "hostname"
  | "port" | "pathname" | "search" | "hash" | "href" => true
  | _ => false

-- #region setter-href
/-- `href` setter (`url.bs` lines 3784-3803). -/
def setHrefAttr (u : UTS46) (q : QueryEncoder) (newValue : String) :
    Except (List ValidationError) (URLRecord × List ValidationError) :=
  let (res, errs, failed) := basicURLParserFull u q true newValue none none none
  if failed then .error errs else .ok (res, errs)
-- #endregion setter-href

-- #region setter-protocol
/-- `protocol` setter (`url.bs` lines 3816-3821). -/
def setProtocolAttr (u : UTS46) (q : QueryEncoder) (u0 : URLRecord) (newValue : String) :
    URLRecord × List ValidationError :=
  let (res, errs, _) :=
    basicURLParserFull u q true (newValue ++ ":") none (some u0) (some .schemeStart)
  (res, errs)
-- #endregion setter-protocol

-- #region setter-username
/-- `username` setter (`url.bs` lines 3828-3837). -/
def setUsernameAttr (u0 : URLRecord) (newValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort u0 then u0
  else setUsername u0 newValue
-- #endregion setter-username

-- #region setter-password
/-- `password` setter (`url.bs` lines 3844-3853). -/
def setPasswordAttr (u0 : URLRecord) (newValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort u0 then u0
  else setPassword u0 newValue
-- #endregion setter-password

-- #region setter-host
/-- `host` setter (`url.bs` lines 3872-3887). -/
def setHostAttr (u : UTS46) (q : QueryEncoder) (u0 : URLRecord) (newValue : String) :
    URLRecord × List ValidationError :=
  if u0.hasOpaquePath then (u0, [])
  else
    let (res, errs, _) :=
      basicURLParserFull u q true newValue none (some u0) (some .host)
    (res, errs)
-- #endregion setter-host

-- #region setter-hostname
/-- `hostname` setter (`url.bs` lines 3901-3911). -/
def setHostnameAttr (u : UTS46) (q : QueryEncoder) (u0 : URLRecord) (newValue : String) :
    URLRecord × List ValidationError :=
  if u0.hasOpaquePath then (u0, [])
  else
    let (res, errs, _) :=
      basicURLParserFull u q true newValue none (some u0) (some .hostname)
    (res, errs)
-- #endregion setter-hostname

-- #region setter-port
/-- `port` setter (`url.bs` lines 3925-3939). -/
def setPortAttr (u : UTS46) (q : QueryEncoder) (u0 : URLRecord) (newValue : String) :
    URLRecord × List ValidationError :=
  if cannotHaveUsernamePasswordPort u0 then (u0, [])
  else if newValue == "" then ({ u0 with port := none }, [])
  else
    let (res, errs, _) :=
      basicURLParserFull u q true newValue none (some u0) (some .port)
    (res, errs)
-- #endregion setter-port

-- #region setter-pathname
/-- `pathname` setter (`url.bs` lines 3946-3958). -/
def setPathnameAttr (u : UTS46) (q : QueryEncoder) (u0 : URLRecord) (newValue : String) :
    URLRecord × List ValidationError :=
  if u0.hasOpaquePath then (u0, [])
  else
    let u1 := { u0 with path := .segments [] }
    let (res, errs, _) :=
      basicURLParserFull u q true newValue none (some u1) (some .pathStart)
    (res, errs)
-- #endregion setter-pathname

-- #region setter-search
/-- `search` setter (`url.bs` lines 3971-3992). -/
def setSearchAttr (u : UTS46) (q : QueryEncoder) (u0 : URLRecord) (newValue : String) :
    URLRecord × List ValidationError :=
  if newValue == "" then ({ u0 with query := none }, [])
  else
    let inp := stripLeadingPrefixChar '?' newValue
    let u1 := { u0 with query := some "" }
    let (res, errs, _) :=
      basicURLParserFull u q true inp none (some u1) (some .query)
    (res, errs)
-- #endregion setter-search

-- #region setter-hash
/-- `hash` setter (`url.bs` lines 4010-4025). -/
def setHashAttr (u : UTS46) (q : QueryEncoder) (u0 : URLRecord) (newValue : String) :
    URLRecord × List ValidationError :=
  if newValue == "" then ({ u0 with fragment := none }, [])
  else
    let inp := stripLeadingPrefixChar '#' newValue
    let u1 := { u0 with fragment := some "" }
    let (res, errs, _) :=
      basicURLParserFull u q true inp none (some u1) (some .fragment)
    (res, errs)
-- #endregion setter-hash

/-- Apply a WHATWG `URL` attribute setter (`url.bs` lines 3784-4025) to `u0`. -/
def applyURLSetter (u : UTS46) (q : QueryEncoder) (setter newValue : String)
    (u0 : URLRecord) : Except (List ValidationError) (URLRecord × List ValidationError) :=
  match setter with
  | "href" => setHrefAttr u q newValue
  | "protocol" => .ok (setProtocolAttr u q u0 newValue)
  | "username" => .ok (setUsernameAttr u0 newValue, [])
  | "password" => .ok (setPasswordAttr u0 newValue, [])
  | "host" => .ok (setHostAttr u q u0 newValue)
  | "hostname" => .ok (setHostnameAttr u q u0 newValue)
  | "port" => .ok (setPortAttr u q u0 newValue)
  | "pathname" => .ok (setPathnameAttr u q u0 newValue)
  | "search" => .ok (setSearchAttr u q u0 newValue)
  | "hash" => .ok (setHashAttr u q u0 newValue)
  | _ => .error []

end URL
