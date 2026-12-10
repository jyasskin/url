module

public import Infra
public import UTS46.Tables

/-!
# Standalone Pure-Lean UTS #46 (`Unicode ToASCII`, Unicode 18.0.0) Specification

Self-contained, total implementation of:
1. Unicode 18.0.0 NFC normalization (Hangul + general canonical decomposition,
   stable canonical ordering, and canonical composition, UAX #15).
2. RFC 3492 Punycode encoding and canonical decoding (RFC 5891 Section 5.4).
3. RFC 5892 Appendix A ContextJ (`U+200C` ZWNJ, `U+200D` ZWJ) and RFC 5893 Bidi rules.
4. UTS #46 Section 4 Processing, Section 4.1 Validity Criteria, and Section 4.2 `ToASCII`
   with `Transitional_Processing = false`, `CheckBidi = true`, `CheckJoiners = true`,
   `IgnoreInvalidPunycode = false`, and `beStrict` controlling `CheckHyphens`,
   `UseSTD3ASCIIRules`, and `VerifyDnsLength`.

Depends ONLY on `Infra` and `UTS46.Tables` (zero `URL` imports).
-/

namespace UTS46

@[expose] public section

/-! ## ASCII Predicates & Label Splitting -/

/-- ASCII characters permitted in a strict UTS #46 STD3 host output (`-`, `.`, `0`..`9`, `a`..`z`). -/
def isSTD3HostChar (char : Char) : Bool :=
  char == '-' || char == '.' || Infra.isASCIIDigit char || Infra.isASCIILowerAlpha char

/-- ASCII characters that are STD3-disallowed and never participate in any Unicode 18.0.0
    canonical NFC composition or UTS #46 case mapping.
    Excludes `<`, `=`, `>` (which canonically compose with `U+0338` COMBINING LONG SOLIDUS
    OVERLAY into `≮`, `≠`, `≯`) and `A`..`Z` (which map to lowercase `a`..`z` in UTS #46
    and compose with combining marks). -/
def isNonComposingNonSTD3ASCII (char : Char) : Bool :=
  char.toNat < 0x80 && !isSTD3HostChar char && !Infra.isASCIIUpperAlpha char &&
  char != '<' && char != '=' && char != '>'

/-- Split a code-point list on U+002E (`.`), preserving empty labels. -/
def splitDot : List Char → List (List Char)
  | [] => [[]]
  | char :: rest =>
      if char == '.' then
        [] :: splitDot rest
      else
        match splitDot rest with
        | [] => [[char]]
        | headLabel :: tailLabels => (char :: headLabel) :: tailLabels

/-- Join label code-point lists with U+002E (`.`). -/
def joinDot (labels : List (List Char)) : List Char :=
  List.intercalate ['.'] labels

/-! ## Unicode 18.0.0 NFC Normalization (UAX #15) -/

/-- Step 1 of NFC: full canonical decomposition of every scalar value. -/
def decomposeAll (chars : List Char) : List Char :=
  chars.flatMap fullDecomp

/-- Stable insertion into a combining-mark run sorted by `Canonical_Combining_Class`.
    Because `sortRunByCombiningClass` folds from the right, `char` preceded all elements
    in `sortedRun`, so equal classes place `char` before `head` to preserve relative order. -/
def insertByCombiningClass (char : Char) : List Char → List Char
  | [] => [char]
  | head :: tail =>
      if canonicalCombiningClass head ≥ canonicalCombiningClass char then
        char :: head :: tail
      else
        head :: insertByCombiningClass char tail

/-- Stable sort of a contiguous non-starter run by `Canonical_Combining_Class`. -/
def sortRunByCombiningClass : List Char → List Char
  | [] => []
  | char :: rest => insertByCombiningClass char (sortRunByCombiningClass rest)

/-- Step 2 of NFC helper: accumulate maximal non-starter runs between starters and sort each run. -/
def canonicalOrderLoop (run : List Char) : List Char → List Char
  | [] => sortRunByCombiningClass run
  | char :: rest =>
      if canonicalCombiningClass char == 0 then
        sortRunByCombiningClass run ++ char :: canonicalOrderLoop [] rest
      else
        canonicalOrderLoop (run ++ [char]) rest

/-- Step 2 of NFC: canonical ordering of every maximal non-starter run between starters. -/
def canonicalOrder (chars : List Char) : List Char :=
  canonicalOrderLoop [] chars

/-- Step 3 of NFC helper: canonical composition starting from an active starter (`ccc = 0`). -/
def canonicalComposeFrom (starter : Char) (marksRev : List Char) (lastCombiningClass : UInt8) :
    List Char → List Char
  | [] => starter :: marksRev.reverse
  | char :: rest =>
      let combiningClass := canonicalCombiningClass char
      if lastCombiningClass < combiningClass || lastCombiningClass == 0 then
        match composePair starter char with
        | some composed => canonicalComposeFrom composed marksRev lastCombiningClass rest
        | none =>
            if combiningClass == 0 then
              (starter :: marksRev.reverse) ++ canonicalComposeFrom char [] 0 rest
            else
              canonicalComposeFrom starter (char :: marksRev) combiningClass rest
      else
        if combiningClass == 0 then
          (starter :: marksRev.reverse) ++ canonicalComposeFrom char [] 0 rest
        else
          canonicalComposeFrom starter (char :: marksRev) combiningClass rest

/-- Step 3 of NFC: canonical composition of a canonically ordered code-point sequence. -/
def canonicalCompose : List Char → List Char
  | [] => []
  | char :: rest =>
      if canonicalCombiningClass char == 0 then
        canonicalComposeFrom char [] 0 rest
      else
        char :: canonicalCompose rest

/-- Unicode 18.0.0 Normalization Form C (`NFC`). -/
def nfc (chars : List Char) : List Char :=
  canonicalCompose (canonicalOrder (decomposeAll chars))

/-! ## RFC 3492 Punycode (Total, Overflow-Safe, Canonical A-Label Check)

RFC 3492 Section 5 Bootstring parameters for Punycode:
`base = 36`, `tmin = 1`, `tmax = 26`, `skew = 38`, `damp = 700`,
`initial_bias = 72`, `initial_n = 128` (`U+0080`), `delimiter = '-'`.
-/

/-- Generalized variable-length integer threshold `t(j)` (RFC 3492 Section 3.3 / Section 6.2–6.3),
    where `baseStep` corresponds to RFC 3492 `k` (`36, 72, 108, ...`), clamped to `[tmin=1, tmax=26]`. -/
def threshold (baseStep bias : Nat) : Nat :=
  if baseStep ≤ bias then 1
  else if baseStep ≥ bias + 26 then 26
  else baseStep - bias

/-- Inner division loop of RFC 3492 Section 6.1 `adapt`: repeatedly scales `delta` down by
    `base - tmin = 35` while `delta > ((base - tmin) * tmax) / 2 = 455`, accumulating
    `baseStep` (RFC 3492 `k`) in increments of `base = 36`. -/
def adaptLoop (delta baseStep : Nat) : Nat :=
  if delta > 455 then
    adaptLoop (delta / 35) (baseStep + 36)
  else
    baseStep + (36 * delta) / (delta + 38)
termination_by delta

/-- RFC 3492 Section 6.1 bias adaptation function (`adapt(delta, numpoints, firsttime)`). -/
def adapt (delta numCodePoints : Nat) (firstTime : Bool) : Nat :=
  let scaled := if firstTime then delta / 700 else delta / 2
  let adjusted := scaled + scaled / numCodePoints
  adaptLoop adjusted 0

/-- Map a base-36 Punycode digit value (`0..25` → `'a'..'z'`, `26..35` → `'0'..'9'`, RFC 3492 Section 5). -/
def encodeDigit (digit : Nat) : Char :=
  if digit < 26 then Char.ofNat (digit + 97) else Char.ofNat (digit + 22)

/-- Parse an ASCII base-36 Punycode digit character into `0..35` (case-insensitive, RFC 3492 Section 5). -/
def decodeDigit (char : Char) : Option Nat :=
  let code := char.toNat
  if 0x30 ≤ code && code ≤ 0x39 then some (code - 0x30 + 26)
  else if 0x41 ≤ code && code ≤ 0x5A then some (code - 0x41)
  else if 0x61 ≤ code && code ≤ 0x7A then some (code - 0x61)
  else none

/-- Encode a non-negative delta as a Punycode generalized variable-length integer
    (RFC 3492 Section 6.3 inner loop; `quotient` = RFC 3492 `q`, `baseStep` = RFC 3492 `k`). -/
def encodeVarInt (quotient baseStep bias : Nat) : List Char :=
  let thresholdVal := threshold baseStep bias
  if belowThreshold : quotient < thresholdVal then
    [encodeDigit quotient]
  else
    let baseMinusThreshold := 36 - thresholdVal
    encodeDigit (thresholdVal + (quotient - thresholdVal) % baseMinusThreshold) ::
      encodeVarInt ((quotient - thresholdVal) / baseMinusThreshold) (baseStep + 36) bias
termination_by quotient
decreasing_by
  have thresholdBounds : 1 ≤ threshold baseStep bias ∧ threshold baseStep bias ≤ 26 := by
    unfold threshold
    split
    · omega
    · split <;> omega
  have divLe : (quotient - threshold baseStep bias) / (36 - threshold baseStep bias) ≤
      quotient - threshold baseStep bias :=
    Nat.div_le_self _ _
  change (quotient - threshold baseStep bias) / (36 - threshold baseStep bias) < quotient
  have : threshold baseStep bias ≤ quotient := Nat.not_lt.mp belowThreshold
  omega

/-- Decode one Punycode generalized variable-length integer from `chars`, failing on invalid digits
    or overflow past `maxIndex` (RFC 3492 Section 6.2 inner loop; `baseStep` = RFC 3492 `k`,
    `index` = RFC 3492 `i`, `weight` = RFC 3492 `w`). -/
def decodeVarInt (chars : List Char) (baseStep bias index weight maxIndex : Nat) :
    Option (Nat × List Char) :=
  match chars with
  | [] => none
  | char :: rest =>
      match decodeDigit char with
      | none => none
      | some digit =>
          let nextIndex := index + digit * weight
          if nextIndex ≥ maxIndex then none
          else
            let thresholdVal := threshold baseStep bias
            if digit < thresholdVal then
              some (nextIndex, rest)
            else
              decodeVarInt rest (baseStep + 36) bias nextIndex (weight * (36 - thresholdVal)) maxIndex

/-- Every successful `decodeVarInt` call consumes at least one character.
    Embedded directly in `UTS46.Spec` because `punycodeDecodeLoop` below uses it to prove
    structural termination on `remaining.length`. -/
theorem decodeVarInt_length_lt (chars : List Char) (baseStep bias index weight maxIndex nextIndex : Nat)
    (rest : List Char)
    (decoded : decodeVarInt chars baseStep bias index weight maxIndex = some (nextIndex, rest)) :
    rest.length < chars.length := by
  induction chars generalizing baseStep index weight with
  | nil => simp [decodeVarInt] at decoded
  | cons char tail ih =>
      unfold decodeVarInt at decoded
      cases digitResult : decodeDigit char with
      | none => simp [digitResult] at decoded
      | some digit =>
          simp only [digitResult] at decoded
          split at decoded
          · simp at decoded
          · split at decoded
            · simp only [Option.some.injEq, Prod.mk.injEq] at decoded
              rcases decoded with ⟨_, rfl⟩
              simp
            · have tailLt := ih (baseStep + 36) (index + digit * weight)
                (weight * (36 - threshold baseStep bias)) decoded
              simp only [List.length_cons]
              omega

/-- Find the smallest scalar value in `codePoints` that is `≥ lowerBound` (`0x110000` if none;
    RFC 3492 Section 6.3 `m = min { c ≥ n }`). -/
def minCodePointGe : List Char → Nat → Nat
  | [], _ => 0x110000
  | char :: rest, lowerBound =>
      let restMin := minCodePointGe rest lowerBound
      if char.toNat ≥ lowerBound && char.toNat < restMin then char.toNat else restMin

/-- Single scan pass of RFC 3492 Section 6.3 encoding for target scalar value `nextCodePoint`
    (RFC 3492 `m`; `basicCount` = `b`, `handledCount` = `h`). -/
def punycodeEncodePass (nextCodePoint basicCount : Nat) :
    List Char → Nat → Nat → Nat → List Char → List Char × Nat × Nat × Nat
  | [], handledCount, delta, bias, output => (output, handledCount, delta, bias)
  | char :: rest, handledCount, delta, bias, output =>
      if char.toNat < nextCodePoint then
        punycodeEncodePass nextCodePoint basicCount rest handledCount (delta + 1) bias output
      else if char.toNat == nextCodePoint then
        let nextOutput := output ++ encodeVarInt delta 36 bias
        let nextBias := adapt delta (handledCount + 1) (handledCount == basicCount)
        punycodeEncodePass nextCodePoint basicCount rest (handledCount + 1) 0 nextBias nextOutput
      else
        punycodeEncodePass nextCodePoint basicCount rest handledCount delta bias output

/-- Outer loop of RFC 3492 Section 6.3 encoding
    (`basicCount` = `b`, `handledCount` = `h`, `codePoint` = `n`). -/
def punycodeEncodeLoop (codePoints : List Char) (basicCount handledCount codePoint delta bias : Nat)
    (output : List Char) : List Char :=
  if remainingCodePoints : handledCount < codePoints.length then
    let nextCodePoint := minCodePointGe codePoints codePoint
    if nextCodePoint < 0x110000 then
      let shiftedDelta := delta + (nextCodePoint - codePoint) * (handledCount + 1)
      let passResult :=
        punycodeEncodePass nextCodePoint basicCount codePoints handledCount shiftedDelta bias output
      let nextOutput := passResult.1
      let nextHandledCount := passResult.2.1
      let nextDelta := passResult.2.2.1
      let nextBias := passResult.2.2.2
      if madeProgress : handledCount < nextHandledCount then
        punycodeEncodeLoop codePoints basicCount nextHandledCount (nextCodePoint + 1)
          (nextDelta + 1) nextBias nextOutput
      else
        nextOutput
    else
      output
  else
    output
termination_by codePoints.length - handledCount
decreasing_by
  dsimp only [nextHandledCount, passResult, nextCodePoint, shiftedDelta] at madeProgress
  omega

/-- Encode a Unicode label as ASCII Punycode without the `"xn--"` ACE prefix (RFC 3492 Section 6.3). -/
def punycodeEncode (codePoints : List Char) : List Char :=
  let basic := codePoints.filter (fun char => char.toNat < 0x80)
  let basicCount := basic.length
  let initialOutput := if basicCount > 0 then basic ++ ['-'] else []
  punycodeEncodeLoop codePoints basicCount basicCount 128 0 72 initialOutput

/-- Split a Punycode string at its last ASCII hyphen-minus (`'-'`), returning `(basic, encoded)` if present. -/
def splitLastDash : List Char → Option (List Char × List Char)
  | [] => none
  | char :: rest =>
      match splitLastDash rest with
      | some (prefixChars, suffixChars) => some (char :: prefixChars, suffixChars)
      | none => if char == '-' then some ([], rest) else none

/-- Outer loop of RFC 3492 Section 6.2 decoding
    (`codePoint` = `n`, `index` = `i`, `output` = decoded Unicode buffer). -/
def punycodeDecodeLoop (remaining output : List Char) (codePoint index bias : Nat) :
    Option (List Char) :=
  match remaining with
  | [] => some output
  | char :: rest =>
      if codePoint ≥ 0x110000 then none
      else
        let outputLenPlusOne := output.length + 1
        let maxIndex := (0x110000 - codePoint) * outputLenPlusOne
        match decodeResult : decodeVarInt (char :: rest) 36 bias index 1 maxIndex with
        | none => none
        | some (nextIndex, restAfterInt) =>
            have _lengthDecreases : restAfterInt.length < (char :: rest).length :=
              decodeVarInt_length_lt (char :: rest) 36 bias index 1 maxIndex nextIndex restAfterInt decodeResult
            let nextCodePoint := codePoint + nextIndex / outputLenPlusOne
            let insertPos := nextIndex % outputLenPlusOne
            let nextBias := adapt (nextIndex - index) outputLenPlusOne (index == 0)
            if (0xD800 ≤ nextCodePoint && nextCodePoint ≤ 0xDFFF) || nextCodePoint ≥ 0x110000 then none
            else
              let nextOutput :=
                output.take insertPos ++ Char.ofNat nextCodePoint :: output.drop insertPos
              punycodeDecodeLoop restAfterInt nextOutput nextCodePoint (insertPos + 1) nextBias
termination_by remaining.length

/-- Decode a Punycode ASCII payload (without `"xn--"`) into Unicode scalar values, requiring at least
    one non-ASCII output code point (RFC 3492 Section 6.2). -/
def punycodeDecodeRaw (encoded : List Char) : Option (List Char) :=
  if encoded.isEmpty || !encoded.all (fun char => char.toNat < 0x80) then none
  else
    let decoded? :=
      match splitLastDash encoded with
      | some (basic, payload) =>
          if payload.isEmpty then none
          else punycodeDecodeLoop payload basic 128 0 72
      | none =>
          punycodeDecodeLoop encoded [] 128 0 72
    match decoded? with
    | none => none
    | some output =>
        if output.any (fun char => char.toNat ≥ 0x80) then some output else none

/-- RFC 3492 + RFC 5891 Section 5.4 canonical Punycode decoding for A-labels (re-encode must match input). -/
def punycodeDecode (encoded : List Char) : Option (List Char) :=
  match punycodeDecodeRaw encoded with
  | none => none
  | some decoded =>
      if punycodeEncode decoded == encoded then some decoded else none

/-! ## RFC 5892 ContextJ & RFC 5893 Bidi Rules

Uses official Unicode UAX #44 `Joining_Type` and UAX #9 `Bidi_Class` property value abbreviations
defined in `UTS46.Tables`:
- `JoiningType`: `.T` = Transparent, `.L` = Left_Joining, `.R` = Right_Joining, `.D` = Dual_Joining.
- `BidiClass`: `.L` = Left_To_Right, `.R` = Right_To_Left, `.AL` = Arabic_Letter,
  `.AN` = Arabic_Number, `.EN` = European_Number, `.ES` = European_Separator,
  `.CS` = Common_Separator, `.ET` = European_Terminator, `.ON` = Other_Neutral,
  `.BN` = Boundary_Neutral, `.NSM` = Nonspacing_Mark.
-/

/-- Scan backwards past `.T` (Transparent) characters for `.L` (Left_Joining) or `.D` (Dual_Joining)
    (RFC 5892 Appendix A.1 ZWNJ rule). -/
def scanLeftJoiner : List Char → Bool
  | [] => false
  | char :: rest =>
      match joiningType char with
      | .T => scanLeftJoiner rest       -- Transparent
      | .L | .D => true                 -- Left_Joining | Dual_Joining
      | _ => false

/-- Scan forwards past `.T` (Transparent) characters for `.R` (Right_Joining) or `.D` (Dual_Joining)
    (RFC 5892 Appendix A.1 ZWNJ rule). -/
def scanRightJoiner : List Char → Bool
  | [] => false
  | char :: rest =>
      match joiningType char with
      | .T => scanRightJoiner rest      -- Transparent
      | .R | .D => true                 -- Right_Joining | Dual_Joining
      | _ => false

/-- Helper verifying RFC 5892 Appendix A.1 (`U+200C` ZWNJ) and A.2 (`U+200D` ZWJ) context rules
    while tracking reversed preceding characters `revPrev`. -/
def checkContextJLoop (revPrev : List Char) : List Char → Bool
  | [] => true
  | char :: rest =>
      let validJoiner :=
        if char == '\u200C' then
          -- U+200C ZWNJ: allowed after Virama (ccc = 9) or between joining characters
          let afterVirama :=
            match revPrev with
            | prevChar :: _ => canonicalCombiningClass prevChar == 9
            | [] => false
          afterVirama || (scanLeftJoiner revPrev && scanRightJoiner rest)
        else if char == '\u200D' then
          -- U+200D ZWJ: allowed only after Virama (ccc = 9)
          match revPrev with
          | prevChar :: _ => canonicalCombiningClass prevChar == 9
          | [] => false
        else true
      validJoiner && checkContextJLoop (char :: revPrev) rest

/-- RFC 5892 Appendix A ContextJ check (`CheckJoiners = true`) for one Unicode label. -/
def checkContextJ (label : List Char) : Bool :=
  checkContextJLoop [] label

/-- True iff `Bidi_Class` triggers RFC 5893 Bidi-domain validation (`.R` Right_To_Left,
    `.AL` Arabic_Letter, or `.AN` Arabic_Number). -/
def isRTLBidi : BidiClass → Bool
  | .R | .AL | .AN => true
  | _ => false

/-- Characters allowed in an RTL label (RFC 5893 Section 2 Rule 2):
    `.R` Right_To_Left, `.AL` Arabic_Letter, `.AN` Arabic_Number, `.EN` European_Number,
    `.ES` European_Separator, `.CS` Common_Separator, `.ET` European_Terminator,
    `.ON` Other_Neutral, `.BN` Boundary_Neutral, `.NSM` Nonspacing_Mark. -/
def isRTLAllowed : BidiClass → Bool
  | .R | .AL | .AN | .EN | .ES | .CS | .ET | .ON | .BN | .NSM => true
  | _ => false

/-- Characters allowed at the end of an RTL label before trailing `.NSM` marks (RFC 5893 Rule 3):
    `.R` Right_To_Left, `.AL` Arabic_Letter, `.EN` European_Number, `.AN` Arabic_Number. -/
def isRTLEnd : BidiClass → Bool
  | .R | .AL | .EN | .AN => true
  | _ => false

/-- Characters allowed in an LTR label within a Bidi domain (RFC 5893 Rule 5):
    `.L` Left_To_Right, `.EN` European_Number, `.ES` European_Separator, `.CS` Common_Separator,
    `.ET` European_Terminator, `.ON` Other_Neutral, `.BN` Boundary_Neutral, `.NSM` Nonspacing_Mark. -/
def isLTRAllowed : BidiClass → Bool
  | .L | .EN | .ES | .CS | .ET | .ON | .BN | .NSM => true
  | _ => false

/-- Characters allowed at the end of an LTR label before trailing `.NSM` marks (RFC 5893 Rule 6):
    `.L` Left_To_Right or `.EN` European_Number. -/
def isLTREnd : BidiClass → Bool
  | .L | .EN => true
  | _ => false

/-- Single-pass RFC 5893 Rules 2–6 checker for one label (`rtl` distinguishes RTL vs. LTR labels,
    `validEnd` tracks whether the last non-`.NSM` character is a valid label ending, and `numType`
    enforces Rule 4 forbidding mixed `.EN` European_Number and `.AN` Arabic_Number in an RTL label). -/
def checkBidiLabelLoop (rtl : Bool) (validEnd : Bool) (numType : Option BidiClass) :
    List Char → Bool
  | [] => validEnd
  | char :: rest =>
      let charBidi := bidiClass char
      if rtl then
        if !isRTLAllowed charBidi then false
        else
          let nextValidEnd :=
            if isRTLEnd charBidi then true else if charBidi == .NSM then validEnd else false
          if charBidi == .EN || charBidi == .AN then
            match numType with
            | none => checkBidiLabelLoop true nextValidEnd (some charBidi) rest
            | some prevNumType =>
                if prevNumType == charBidi then checkBidiLabelLoop true nextValidEnd numType rest else false
          else
            checkBidiLabelLoop true nextValidEnd numType rest
      else
        if !isLTRAllowed charBidi then false
        else
          let nextValidEnd :=
            if isLTREnd charBidi then true else if charBidi == .NSM then validEnd else false
          checkBidiLabelLoop false nextValidEnd numType rest

/-- RFC 5893 Section 2 Bidi validity check for a single label in a Bidi domain (Rule 1 dispatches
    on the first character: `.R`/`.AL` starts an RTL label, `.L` starts an LTR label). -/
def checkBidiLabel : List Char → Bool
  | [] => true
  | char :: rest =>
      match bidiClass char with
      | .R | .AL => checkBidiLabelLoop true false none (char :: rest) -- Right_To_Left | Arabic_Letter
      | .L => checkBidiLabelLoop false false none (char :: rest)      -- Left_To_Right
      | _ => false

/-- RFC 5893 Bidi check across all labels of a domain: active only if at least one label contains
    an RTL character (`.R`, `.AL`, or `.AN`). -/
def checkDomainBidi (labels : List (List Char)) : Bool :=
  if labels.any (fun label => label.any (fun char => isRTLBidi (bidiClass char))) then
    labels.all checkBidiLabel
  else
    true

/-! ## UTS #46 Section 4 Processing, Validity Criteria & `ToASCII` -/

/-- UTS #46 Section 4 Step 1: map every code point using the Unicode 18.0.0 IDNA mapping table,
    failing (`none`) if any code point is disallowed. -/
def mapChars : List Char → Option (List Char)
  | [] => some []
  | char :: rest =>
      match mapCodePoint char with
      | .valid => (mapChars rest).map (char :: ·)
      | .ignored => mapChars rest
      | .mapped replacement => (mapChars rest).map (replacement ++ ·)
      | .disallowed => none

/-- True iff `label` starts with the Punycode ACE prefix `"xn--"`. -/
def startsWithXN : List Char → Bool
  | 'x' :: 'n' :: '-' :: '-' :: _ => true
  | _ => false

/-- True iff `label` contains `'-'` at both 0-based positions 2 and 3 (UTS #46 Validity Criterion V2). -/
def hasHyphensAtPositions3And4 : List Char → Bool
  | _ :: _ :: '-' :: '-' :: _ => true
  | _ => false

/-- UTS #46 Section 4.1 Validity Criteria (V1–V8; V8 = `CheckJoiners` / ContextJ);
    `CheckBidi` is applied per domain in `processing`. -/
def validateLabel (label : List Char) (checkHyphens useStd3 fromPunycode : Bool) : Bool :=
  -- V1: label must be in NFC
  (nfc label == label) &&
  -- V2 & V3: hyphens (when CheckHyphens is true)
  (!checkHyphens || (!hasHyphensAtPositions3And4 label && label.head? != some '-' && label.getLast? != some '-')) &&
  -- V4: decoded Punycode label must not start with "xn--"
  (!fromPunycode || !startsWithXN label) &&
  -- V6: must not begin with a combining mark
  (match label with | [] => true | firstChar :: _ => !isCombiningMark firstChar) &&
  -- V5 & V7 & U1: every code point must be valid (and STD3 ASCII if UseSTD3ASCIIRules)
  label.all (fun char =>
    char != '.' &&
    (mapCodePoint char == .valid) &&
    (!useStd3 || char.toNat ≥ 0x80 || isSTD3HostChar char)) &&
  -- V8 / ContextJ: CheckJoiners = true
  checkContextJ label

/-- UTS #46 Section 4 Step 4: decode `"xn--"` A-labels via canonical Punycode and validate every label. -/
def processLabel (label : List Char) (beStrict : Bool) : Option (List Char) :=
  if startsWithXN label then
    if !label.all (fun char => char.toNat < 0x80) then none
    else
      match punycodeDecode (label.drop 4) with
      | none => none
      | some decoded =>
          if validateLabel decoded beStrict beStrict true then some decoded else none
  else
    if validateLabel label beStrict beStrict false then some label else none

/-- Apply `processLabel` to every label in a domain, failing if any label fails. -/
def processLabels (beStrict : Bool) : List (List Char) → Option (List (List Char))
  | [] => some []
  | label :: rest =>
      match processLabel label beStrict, processLabels beStrict rest with
      | some processedLabel, some processedRest => some (processedLabel :: processedRest)
      | _, _ => none

/-- Encode a validated Unicode label to ASCII, adding `"xn--"` + Punycode if it contains any non-ASCII code point. -/
def encodeLabel (label : List Char) : List Char :=
  if label.all (fun char => char.toNat < 0x80) then label
  else ['x', 'n', '-', '-'] ++ punycodeEncode label

/-- UTS #46 Section 4.2 `VerifyDnsLength`: total ASCII length in `1..253` and every label in `1..63`
    (rejects empty labels, including a trailing dot, per the non-empty `1..63` label length check). -/
def verifyDnsLength (asciiLabels : List (List Char)) : Bool :=
  let total := (joinDot asciiLabels).length
  1 ≤ total && total ≤ 253 && asciiLabels.all (fun label => 1 ≤ label.length && label.length ≤ 63)

/-- UTS #46 Section 4 Processing (returns validated Unicode labels). -/
def processing (domain : String) (beStrict : Bool) : Option (List (List Char)) :=
  match mapChars domain.toList with
  | none => none
  | some mapped =>
      let normalized := nfc mapped
      let labels := splitDot normalized
      match processLabels beStrict labels with
      | none => none
      | some outputLabels =>
          if checkDomainBidi outputLabels then some outputLabels else none

/-- UTS #46 Section 4.2 `ToASCII` with WHATWG URL flags (`Transitional_Processing = false`,
    `CheckBidi = true`, `CheckJoiners = true`, `IgnoreInvalidPunycode = false`,
    `CheckHyphens = UseSTD3ASCIIRules = VerifyDnsLength = beStrict`). -/
def toASCII (domain : String) (beStrict : Bool) : Option String :=
  match processing domain beStrict with
  | none => none
  | some outputLabels =>
      let asciiLabels := outputLabels.map encodeLabel
      if beStrict && !verifyDnsLength asciiLabels then none
      else some (String.ofList (joinDot asciiLabels))

end

end UTS46
