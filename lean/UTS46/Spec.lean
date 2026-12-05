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
def isSTD3HostChar (c : Char) : Bool :=
  c == '-' || c == '.' || Infra.isASCIIDigit c || Infra.isASCIILowerAlpha c

/-- ASCII characters that are STD3-disallowed, not uppercase ASCII, and never participate in
    any Unicode 18.0.0 canonical NFC composition (every STD3-disallowed ASCII code point
    except `<`, `=`, `>`, and `A`..`Z`). -/
def isNonComposingNonSTD3ASCII (c : Char) : Bool :=
  c.toNat < 0x80 && !isSTD3HostChar c && !Infra.isASCIIUpperAlpha c &&
  c != '<' && c != '=' && c != '>'

/-- Split a code-point list on U+002E (`.`), preserving empty labels. -/
def splitDot : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c == '.' then
        [] :: splitDot cs
      else
        match splitDot cs with
        | [] => [[c]]
        | p :: ps => (c :: p) :: ps

/-- Join label code-point lists with U+002E (`.`). -/
def joinDot (labels : List (List Char)) : List Char :=
  List.intercalate ['.'] labels

/-! ## Unicode 18.0.0 NFC Normalization (UAX #15) -/

/-- Step 1 of NFC: full canonical decomposition of every scalar value. -/
def decompAll (cs : List Char) : List Char :=
  cs.flatMap fullDecomp

/-- Stable insertion into a combining-mark run sorted by `Canonical_Combining_Class`.
    Because `sortRunByCCC` folds from the right, `c` preceded all elements in `xs`, so
    equal classes place `c` before `x` to preserve relative order. -/
def insertByCCC (c : Char) : List Char → List Char
  | [] => [c]
  | x :: xs =>
      if canonicalCombiningClass x ≥ canonicalCombiningClass c then
        c :: x :: xs
      else
        x :: insertByCCC c xs

/-- Stable sort of a contiguous non-starter run by `Canonical_Combining_Class`. -/
def sortRunByCCC : List Char → List Char
  | [] => []
  | c :: cs => insertByCCC c (sortRunByCCC cs)

/-- Step 2 of NFC: canonical ordering of every maximal non-starter run between starters. -/
def canonicalOrderAux (run : List Char) : List Char → List Char
  | [] => sortRunByCCC run
  | c :: cs =>
      if canonicalCombiningClass c == 0 then
        sortRunByCCC run ++ c :: canonicalOrderAux [] cs
      else
        canonicalOrderAux (run ++ [c]) cs

def canonicalOrder (cs : List Char) : List Char :=
  canonicalOrderAux [] cs

/-- Step 3 of NFC: canonical composition starting from an active starter (`ccc = 0`). -/
def canonicalComposeFrom (starter : Char) (marksRev : List Char) (lastCC : UInt8) :
    List Char → List Char
  | [] => starter :: marksRev.reverse
  | ch :: rest =>
      let cc := canonicalCombiningClass ch
      if lastCC < cc || lastCC == 0 then
        match composePair starter ch with
        | some comp => canonicalComposeFrom comp marksRev lastCC rest
        | none =>
            if cc == 0 then
              (starter :: marksRev.reverse) ++ canonicalComposeFrom ch [] 0 rest
            else
              canonicalComposeFrom starter (ch :: marksRev) cc rest
      else
        if cc == 0 then
          (starter :: marksRev.reverse) ++ canonicalComposeFrom ch [] 0 rest
        else
          canonicalComposeFrom starter (ch :: marksRev) cc rest

def canonicalCompose : List Char → List Char
  | [] => []
  | ch :: rest =>
      if canonicalCombiningClass ch == 0 then
        canonicalComposeFrom ch [] 0 rest
      else
        ch :: canonicalCompose rest

/-- Unicode 18.0.0 Normalization Form C (`NFC`). -/
def nfc (cs : List Char) : List Char :=
  canonicalCompose (canonicalOrder (decompAll cs))

/-! ## RFC 3492 Punycode (Total, Overflow-Safe, Canonical A-Label Check) -/

def threshold (k bias : Nat) : Nat :=
  if k ≤ bias then 1
  else if k ≥ bias + 26 then 26
  else k - bias

def adaptLoop (delta k : Nat) : Nat :=
  if h : delta > 455 then
    adaptLoop (delta / 35) (k + 36)
  else
    k + (36 * delta) / (delta + 38)
termination_by delta

def adapt (delta numpoints : Nat) (firsttime : Bool) : Nat :=
  let d1 := if firsttime then delta / 700 else delta / 2
  let d2 := d1 + d1 / numpoints
  adaptLoop d2 0

def encodeDigit (d : Nat) : Char :=
  if d < 26 then Char.ofNat (d + 97) else Char.ofNat (d + 22)

def decodeDigit (c : Char) : Option Nat :=
  let n := c.toNat
  if 0x30 ≤ n && n ≤ 0x39 then some (n - 0x30 + 26)
  else if 0x41 ≤ n && n ≤ 0x5A then some (n - 0x41)
  else if 0x61 ≤ n && n ≤ 0x7A then some (n - 0x61)
  else none

def encodeVarInt (q k bias : Nat) : List Char :=
  let t := threshold k bias
  if hlt : q < t then
    [encodeDigit q]
  else
    let baseMinusT := 36 - t
    encodeDigit (t + (q - t) % baseMinusT) ::
      encodeVarInt ((q - t) / baseMinusT) (k + 36) bias
termination_by q
decreasing_by
  have ht : 1 ≤ threshold k bias ∧ threshold k bias ≤ 26 := by
    unfold threshold
    split
    · omega
    · split <;> omega
  have hdiv : (q - threshold k bias) / (36 - threshold k bias) ≤ q - threshold k bias :=
    Nat.div_le_self _ _
  change (q - threshold k bias) / (36 - threshold k bias) < q
  have : threshold k bias ≤ q := Nat.not_lt.mp hlt
  omega

def decodeVarInt (cs : List Char) (k bias i w maxI : Nat) : Option (Nat × List Char) :=
  match cs with
  | [] => none
  | c :: rest =>
      match decodeDigit c with
      | none => none
      | some d =>
          let i' := i + d * w
          if i' ≥ maxI then none
          else
            let t := threshold k bias
            if d < t then
              some (i', rest)
            else
              decodeVarInt rest (k + 36) bias i' (w * (36 - t)) maxI

theorem decodeVarInt_length_lt (cs : List Char) (k bias i w maxI i' : Nat) (rest : List Char)
    (h : decodeVarInt cs k bias i w maxI = some (i', rest)) :
    rest.length < cs.length := by
  induction cs generalizing k i w with
  | nil => simp [decodeVarInt] at h
  | cons c tl ih =>
      unfold decodeVarInt at h
      cases hd : decodeDigit c with
      | none => simp [hd] at h
      | some d =>
          simp only [hd] at h
          split at h
          · simp at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              simp
            · have hlt := ih (k + 36) (i + d * w) (w * (36 - threshold k bias)) h
              simp only [List.length_cons]
              omega

def minCodePointGe : List Char → Nat → Nat
  | [], _ => 0x110000
  | c :: cs, n =>
      let rest := minCodePointGe cs n
      if c.toNat ≥ n && c.toNat < rest then c.toNat else rest

def punycodeEncodePass (m b : Nat) :
    List Char → Nat → Nat → Nat → List Char → List Char × Nat × Nat × Nat
  | [], h, delta, bias, acc => (acc, h, delta, bias)
  | c :: cs, h, delta, bias, acc =>
      if c.toNat < m then
        punycodeEncodePass m b cs h (delta + 1) bias acc
      else if c.toNat == m then
        let acc' := acc ++ encodeVarInt delta 36 bias
        let bias' := adapt delta (h + 1) (h == b)
        punycodeEncodePass m b cs (h + 1) 0 bias' acc'
      else
        punycodeEncodePass m b cs h delta bias acc

def punycodeEncodeLoop (cps : List Char) (b h n delta bias : Nat) (acc : List Char) : List Char :=
  if hlt : h < cps.length then
    let m := minCodePointGe cps n
    if hm : m < 0x110000 then
      let delta1 := delta + (m - n) * (h + 1)
      let res := punycodeEncodePass m b cps h delta1 bias acc
      let acc' := res.1
      let h' := res.2.1
      let delta' := res.2.2.1
      let bias' := res.2.2.2
      if hinc : h < h' then
        punycodeEncodeLoop cps b h' (m + 1) (delta' + 1) bias' acc'
      else
        acc'
    else
      acc
  else
    acc
termination_by cps.length - h
decreasing_by
  dsimp only [h', res, m, delta1] at hinc
  omega

def punycodeEncode (cps : List Char) : List Char :=
  let basic := cps.filter (fun c => c.toNat < 0x80)
  let b := basic.length
  let acc0 := if b > 0 then basic ++ ['-'] else []
  punycodeEncodeLoop cps b b 128 0 72 acc0

def splitLastDash : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
      match splitLastDash cs with
      | some (pre, post) => some (c :: pre, post)
      | none => if c == '-' then some ([], cs) else none

def punycodeDecodeLoop (rest out : List Char) (n i bias : Nat) : Option (List Char) :=
  match rest with
  | [] => some out
  | c :: cs =>
      if n ≥ 0x110000 then none
      else
        let outLen := out.length + 1
        let maxI := (0x110000 - n) * outLen
        match hdec : decodeVarInt (c :: cs) 36 bias i 1 maxI with
        | none => none
        | some (i', rest') =>
            have _hlt : rest'.length < (c :: cs).length :=
              decodeVarInt_length_lt (c :: cs) 36 bias i 1 maxI i' rest' hdec
            let n' := n + i' / outLen
            let pos := i' % outLen
            let bias' := adapt (i' - i) outLen (i == 0)
            if (0xD800 ≤ n' && n' ≤ 0xDFFF) || n' ≥ 0x110000 then none
            else
              let out' := out.take pos ++ Char.ofNat n' :: out.drop pos
              punycodeDecodeLoop rest' out' n' (pos + 1) bias'
termination_by rest.length

def punycodeDecodeRaw (enc : List Char) : Option (List Char) :=
  if enc.isEmpty || !enc.all (fun c => c.toNat < 0x80) then none
  else
    let res? :=
      match splitLastDash enc with
      | some (basic, encoded) =>
          if encoded.isEmpty then none
          else punycodeDecodeLoop encoded basic 128 0 72
      | none =>
          punycodeDecodeLoop enc [] 128 0 72
    match res? with
    | none => none
    | some out =>
        if out.any (fun c => c.toNat ≥ 0x80) then some out else none

/-- RFC 3492 + RFC 5891 Section 5.4 canonical Punycode decoding for A-labels. -/
def punycodeDecode (enc : List Char) : Option (List Char) :=
  match punycodeDecodeRaw enc with
  | none => none
  | some dec =>
      if punycodeEncode dec == enc then some dec else none

/-! ## RFC 5892 ContextJ & RFC 5893 Bidi Rules -/

def scanLeftJoiner : List Char → Bool
  | [] => false
  | c :: cs =>
      match joiningType c with
      | .T => scanLeftJoiner cs
      | .L | .D => true
      | _ => false

def scanRightJoiner : List Char → Bool
  | [] => false
  | c :: cs =>
      match joiningType c with
      | .T => scanRightJoiner cs
      | .R | .D => true
      | _ => false

def checkContextJAux (revPrev : List Char) : List Char → Bool
  | [] => true
  | c :: rest =>
      let ok :=
        if c == '\u200C' then
          let afterVirama :=
            match revPrev with
            | p :: _ => canonicalCombiningClass p == 9
            | [] => false
          afterVirama || (scanLeftJoiner revPrev && scanRightJoiner rest)
        else if c == '\u200D' then
          match revPrev with
          | p :: _ => canonicalCombiningClass p == 9
          | [] => false
        else true
      ok && checkContextJAux (c :: revPrev) rest

def checkContextJ (lbl : List Char) : Bool :=
  checkContextJAux [] lbl

def isRTLBidi : BidiClass → Bool
  | .R | .AL | .AN => true
  | _ => false

def isRTLAllowed : BidiClass → Bool
  | .R | .AL | .AN | .EN | .ES | .CS | .ET | .ON | .BN | .NSM => true
  | _ => false

def isRTLEnd : BidiClass → Bool
  | .R | .AL | .EN | .AN => true
  | _ => false

def isLTRAllowed : BidiClass → Bool
  | .L | .EN | .ES | .CS | .ET | .ON | .BN | .NSM => true
  | _ => false

def isLTREnd : BidiClass → Bool
  | .L | .EN => true
  | _ => false

def checkBidiLabelAux (rtl : Bool) (validEnd : Bool) (numType : Option BidiClass) :
    List Char → Bool
  | [] => validEnd
  | c :: cs =>
      let d := bidiClass c
      if rtl then
        if !isRTLAllowed d then false
        else
          let validEnd' := if isRTLEnd d then true else if d == .NSM then validEnd else false
          if d == .EN || d == .AN then
            match numType with
            | none => checkBidiLabelAux true validEnd' (some d) cs
            | some prev =>
                if prev == d then checkBidiLabelAux true validEnd' numType cs else false
          else
            checkBidiLabelAux true validEnd' numType cs
      else
        if !isLTRAllowed d then false
        else
          let validEnd' := if isLTREnd d then true else if d == .NSM then validEnd else false
          checkBidiLabelAux false validEnd' numType cs

def checkBidiLabel : List Char → Bool
  | [] => true
  | c :: cs =>
      match bidiClass c with
      | .R | .AL => checkBidiLabelAux true false none (c :: cs)
      | .L => checkBidiLabelAux false false none (c :: cs)
      | _ => false

def checkDomainBidi (labels : List (List Char)) : Bool :=
  if labels.any (fun lbl => lbl.any (fun c => isRTLBidi (bidiClass c))) then
    labels.all checkBidiLabel
  else
    true

/-! ## UTS #46 Section 4 Processing, Validity Criteria & `ToASCII` -/

def mapChars : List Char → Option (List Char)
  | [] => some []
  | c :: cs =>
      match mapCodePoint c with
      | .valid => (mapChars cs).map (c :: ·)
      | .ignored => mapChars cs
      | .mapped rep => (mapChars cs).map (rep ++ ·)
      | .disallowed => none

def startsWithXN : List Char → Bool
  | 'x' :: 'n' :: '-' :: '-' :: _ => true
  | _ => false

def hasHyphensAt34 : List Char → Bool
  | _ :: _ :: '-' :: '-' :: _ => true
  | _ => false

def validateLabel (lbl : List Char) (checkHyphens useStd3 fromPunycode : Bool) : Bool :=
  -- V1: label must be in NFC
  (nfc lbl == lbl) &&
  -- V2 & V3: hyphens (when CheckHyphens is true)
  (!checkHyphens || (!hasHyphensAt34 lbl && lbl.head? != some '-' && lbl.getLast? != some '-')) &&
  -- V4: decoded Punycode label must not start with "xn--"
  (!fromPunycode || !startsWithXN lbl) &&
  -- V6: must not begin with a combining mark
  (match lbl with | [] => true | c :: _ => !isCombiningMark c) &&
  -- V5 & V7 & U1: every code point must be valid (and STD3 ASCII if UseSTD3ASCIIRules)
  lbl.all (fun c =>
    c != '.' &&
    (mapCodePoint c == .valid) &&
    (!useStd3 || c.toNat ≥ 0x80 || isSTD3HostChar c)) &&
  -- V8 / ContextJ: CheckJoiners = true
  checkContextJ lbl

def processLabel (lbl : List Char) (beStrict : Bool) : Option (List Char) :=
  if startsWithXN lbl then
    if !lbl.all (fun c => c.toNat < 0x80) then none
    else
      match punycodeDecode (lbl.drop 4) with
      | none => none
      | some dec =>
          if validateLabel dec beStrict beStrict true then some dec else none
  else
    if validateLabel lbl beStrict beStrict false then some lbl else none

def processLabels (beStrict : Bool) : List (List Char) → Option (List (List Char))
  | [] => some []
  | lbl :: rest =>
      match processLabel lbl beStrict, processLabels beStrict rest with
      | some l', some ls' => some (l' :: ls')
      | _, _ => none

def encodeLabel (lbl : List Char) : List Char :=
  if lbl.all (fun c => c.toNat < 0x80) then lbl
  else ['x', 'n', '-', '-'] ++ punycodeEncode lbl

def verifyDnsLength (asciiLabels : List (List Char)) : Bool :=
  let total := (joinDot asciiLabels).length
  1 ≤ total && total ≤ 253 && asciiLabels.all (fun l => 1 ≤ l.length && l.length ≤ 63)

/-- UTS #46 Section 4 Processing (returns validated Unicode labels). -/
def processing (domain : String) (beStrict : Bool) : Option (List (List Char)) :=
  match mapChars domain.toList with
  | none => none
  | some mapped =>
      let norm := nfc mapped
      let labels := splitDot norm
      match processLabels beStrict labels with
      | none => none
      | some outLabels =>
          if checkDomainBidi outLabels then some outLabels else none

/-- UTS #46 Section 4.2 `ToASCII` with WHATWG URL flags (`Transitional_Processing = false`,
    `CheckBidi = true`, `CheckJoiners = true`, `IgnoreInvalidPunycode = false`,
    `CheckHyphens = UseSTD3ASCIIRules = VerifyDnsLength = beStrict`). -/
def toASCII (domain : String) (beStrict : Bool) : Option String :=
  match processing domain beStrict with
  | none => none
  | some outLabels =>
      let asciiLabels := outLabels.map encodeLabel
      if beStrict && !verifyDnsLength asciiLabels then none
      else some (String.ofList (joinDot asciiLabels))

end

end UTS46
