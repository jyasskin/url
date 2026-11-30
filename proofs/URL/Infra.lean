import URL.Types

namespace URL

/-! ## WHATWG Infra & Encoding Primitives -/

def isC0Control (c : Char) : Bool :=
  c.toNat ≤ 0x1F

def isC0OrSpace (c : Char) : Bool :=
  c.toNat ≤ 0x20

def isASCIITabOrNewline (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\r'

def isASCIIDigit (c : Char) : Bool :=
  0x30 ≤ c.toNat && c.toNat ≤ 0x39

def isASCIIUpperAlpha (c : Char) : Bool :=
  0x41 ≤ c.toNat && c.toNat ≤ 0x5A

def isASCIILowerAlpha (c : Char) : Bool :=
  0x61 ≤ c.toNat && c.toNat ≤ 0x7A

def isASCIIAlpha (c : Char) : Bool :=
  isASCIIUpperAlpha c || isASCIILowerAlpha c

def isASCIIAlnum (c : Char) : Bool :=
  isASCIIAlpha c || isASCIIDigit c

def isASCIIHexDigit (c : Char) : Bool :=
  isASCIIDigit c || (0x41 ≤ c.toNat && c.toNat ≤ 0x46) || (0x61 ≤ c.toNat && c.toNat ≤ 0x66)

def isASCII (c : Char) : Bool :=
  c.toNat ≤ 0x7F

def isASCIIString (s : String) : Bool :=
  s.toList.all isASCII

def asciiLowerChar (c : Char) : Char :=
  if isASCIIUpperAlpha c then Char.ofNat (c.toNat + 0x20) else c

def asciiLowercase (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

def isNoncharacter (c : Char) : Bool :=
  let n := c.toNat
  (0xFDD0 ≤ n && n ≤ 0xFDEF) ||
    (n ≤ 0x10FFFF && (n % 0x10000 == 0xFFFE || n % 0x10000 == 0xFFFF))

def decDigitVal (c : Char) : Nat :=
  if isASCIIDigit c then c.toNat - 0x30 else 0

def hexDigitVal (c : Char) : Nat :=
  if isASCIIDigit c then c.toNat - 0x30
  else if 0x41 ≤ c.toNat && c.toNat ≤ 0x46 then c.toNat - 0x41 + 10
  else if 0x61 ≤ c.toNat && c.toNat ≤ 0x66 then c.toNat - 0x61 + 10
  else 0

def parseDecNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + decDigitVal c) 0

def parseHexNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 16 + hexDigitVal c) 0

def upperHexDigitChar (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (0x30 + d) else Char.ofNat (0x41 + (d - 10))

def lowerHexDigitChar (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (0x30 + d) else Char.ofNat (0x61 + (d - 10))

def natToDecPosList : Nat → List Char
  | 0 => []
  | k + 1 => natToDecPosList ((k + 1) / 10) ++ [Char.ofNat (0x30 + (k + 1) % 10)]
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos k) (by decide : 1 < 10)

def natToDecList (n : Nat) : List Char :=
  if n == 0 then ['0'] else natToDecPosList n

def natToDec (n : Nat) : String :=
  String.ofList (natToDecList n)

def natToLowerHexList (n : Nat) : List Char :=
  if n < 16 then [lowerHexDigitChar n]
  else natToLowerHexList (n / 16) ++ [lowerHexDigitChar (n % 16)]
termination_by n
decreasing_by
  have hn : 0 < n := by omega
  exact Nat.div_lt_self hn (by decide)

def natToLowerHex (n : Nat) : String :=
  String.ofList (natToLowerHexList n)

/-! ## List Splitting and Stripping -/

def splitFirstChar (p : Char → Bool) : List Char → List Char × Option (Char × List Char)
  | [] => ([], none)
  | c :: cs =>
      if p c then ([], some (c, cs))
      else
        let (pre, rest) := splitFirstChar p cs
        (c :: pre, rest)

def splitLastChar (p : Char → Bool) : List Char → Option (List Char × Char × List Char)
  | [] => none
  | c :: cs =>
      match splitLastChar p cs with
      | some (pre, sep, post) => some (c :: pre, sep, post)
      | none => if p c then some ([], c, cs) else none

def splitOnChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c == sep then [] :: splitOnChar sep cs
      else
        match splitOnChar sep cs with
        | [] => [[c]]
        | seg :: rest => (c :: seg) :: rest

def dropWhileChar (p : Char → Bool) : List Char → List Char
  | [] => []
  | c :: cs => if p c then dropWhileChar p cs else c :: cs

def dropWhileEndChar (p : Char → Bool) (cs : List Char) : List Char :=
  (dropWhileChar p cs.reverse).reverse

def trimC0SpaceList (cs : List Char) : List Char × Nat × Nat :=
  let leading := cs.takeWhile isC0OrSpace
  let afterLead := dropWhileChar isC0OrSpace cs
  let trailing := (afterLead.reverse.takeWhile isC0OrSpace).reverse
  let trimmed := dropWhileEndChar isC0OrSpace afterLead
  (trimmed, leading.length, trailing.length)

def stripTabNLList (cs : List Char) : List Char × Nat :=
  let removed := cs.countP isASCIITabOrNewline
  let cleaned := cs.filter (!isASCIITabOrNewline ·)
  (cleaned, removed)

/-! ## UTF-8 Encoding & Decoding (Encoding Standard §8.1–8.2) -/

def utf8EncodeCharList (c : Char) : List UInt8 :=
  let n := c.toNat
  if n < 0x80 then
    [n.toUInt8]
  else if n < 0x800 then
    [((n >>> 6) ||| 0xC0).toUInt8, ((n &&& 0x3F) ||| 0x80).toUInt8]
  else if n < 0x10000 then
    [((n >>> 12) ||| 0xE0).toUInt8, (((n >>> 6) &&& 0x3F) ||| 0x80).toUInt8, ((n &&& 0x3F) ||| 0x80).toUInt8]
  else
    [((n >>> 18) ||| 0xF0).toUInt8, (((n >>> 12) &&& 0x3F) ||| 0x80).toUInt8,
     (((n >>> 6) &&& 0x3F) ||| 0x80).toUInt8, ((n &&& 0x3F) ||| 0x80).toUInt8]

def utf8EncodeList (cs : List Char) : List UInt8 :=
  cs.flatMap utf8EncodeCharList

def utf8EncodeString (s : String) : List UInt8 :=
  utf8EncodeList s.toList

structure UTF8DecState where
  codePoint : Nat := 0
  bytesSeen : Nat := 0
  bytesNeeded : Nat := 0
  lowerBoundary : Nat := 0x80
  upperBoundary : Nat := 0xBF
  deriving Repr, Inhabited

def utf8DecodeAux (st : UTF8DecState) (bs : List UInt8) : List Char :=
  match bs with
  | [] => if st.bytesNeeded != 0 then ['\uFFFD'] else []
  | b :: rest =>
      let bn := b.toNat
      if st.bytesNeeded == 0 then
        if bn ≤ 0x7F then
          Char.ofNat bn :: utf8DecodeAux {} rest
        else if 0xC2 ≤ bn && bn ≤ 0xDF then
          utf8DecodeAux { codePoint := bn &&& 0x1F, bytesNeeded := 1 } rest
        else if 0xE0 ≤ bn && bn ≤ 0xEF then
          let lb := if bn == 0xE0 then 0xA0 else 0x80
          let ub := if bn == 0xED then 0x9F else 0xBF
          utf8DecodeAux { codePoint := bn &&& 0x0F, bytesNeeded := 2, lowerBoundary := lb, upperBoundary := ub } rest
        else if 0xF0 ≤ bn && bn ≤ 0xF4 then
          let lb := if bn == 0xF0 then 0x90 else 0x80
          let ub := if bn == 0xF4 then 0x8F else 0xBF
          utf8DecodeAux { codePoint := bn &&& 0x07, bytesNeeded := 3, lowerBoundary := lb, upperBoundary := ub } rest
        else
          '\uFFFD' :: utf8DecodeAux {} rest
      else
        if !(st.lowerBoundary ≤ bn && bn ≤ st.upperBoundary) then
          '\uFFFD' :: utf8DecodeAux {} (b :: rest)
        else
          let cp := (st.codePoint <<< 6) ||| (bn &&& 0x3F)
          let seen := st.bytesSeen + 1
          if seen ≠ st.bytesNeeded then
            utf8DecodeAux { st with codePoint := cp, bytesSeen := seen, lowerBoundary := 0x80, upperBoundary := 0xBF } rest
          else
            Char.ofNat cp :: utf8DecodeAux {} rest
termination_by (bs.length, if st.bytesNeeded == 0 then 0 else 1)
decreasing_by
  all_goals simp_all [Prod.lex_def]
  all_goals omega

def utf8DecodeList (bs : List UInt8) : List Char :=
  utf8DecodeAux {} bs

def utf8Decode (bs : List UInt8) : String :=
  String.ofList (utf8DecodeList bs)

def utf8DecodeWithoutBOMList : List UInt8 → List Char
  | 0xEF :: 0xBB :: 0xBF :: bs => utf8DecodeList bs
  | bs => utf8DecodeList bs

def utf8DecodeWithoutBOM (bs : List UInt8) : String :=
  String.ofList (utf8DecodeWithoutBOMList bs)

/-! ## List Splitting Algebraic Lemmas -/

theorem splitFirstChar_eq_none_iff (p : Char → Bool) (cs : List Char) :
    splitFirstChar p cs = (cs, none) ↔ ∀ x ∈ cs, p x = false := by
  induction cs with
  | nil => simp [splitFirstChar]
  | cons x xs ih =>
      simp only [splitFirstChar]
      cases hx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp, hx, true_and]
        rw [← ih, Prod.mk.injEq, List.cons.injEq, Prod.mk.injEq]
        simp
      · simp [hx]

theorem splitFirstChar_eq_some_iff (p : Char → Bool) (cs pre : List Char) (c : Char) (post : List Char) :
    splitFirstChar p cs = (pre, some (c, post)) ↔
      cs = pre ++ c :: post ∧ p c = true ∧ ∀ x ∈ pre, p x = false := by
  induction cs generalizing pre with
  | nil => simp [splitFirstChar]
  | cons x xs ih =>
      simp only [splitFirstChar]
      cases hx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h
          cases pre with
          | nil =>
              simp only [Prod.mk.injEq] at h
              cases h.1
          | cons y ys =>
              have hxy : x = y := (List.cons.inj (Prod.mk.inj h).1).1
              have hys : splitFirstChar p xs = (ys, some (c, post)) :=
                Prod.ext (List.cons.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2
              rcases (ih ys).mp hys with ⟨hxs, hc, hpre_ys⟩
              subst hxy
              refine ⟨by simp [hxs], hc, ?_⟩
              intro z hz
              simp only [List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact hx
              · exact hpre_ys z hz
        · rintro ⟨hcs, hc, hpre⟩
          cases pre with
          | nil =>
              simp only [List.nil_append] at hcs
              cases hcs
              simp [hc] at hx
          | cons y ys =>
              simp only [List.cons_append] at hcs
              cases hcs
              have hys : splitFirstChar p (ys ++ c :: post) = (ys, some (c, post)) :=
                (ih ys).mpr ⟨rfl, hc, fun z hz => hpre z (by simp [hz])⟩
              simp [hys]
      · simp only [↓reduceIte, Prod.mk.injEq, Option.some.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, hx, fun _ h => nomatch h⟩
        · rintro ⟨hcs, hc, hpre⟩
          cases pre with
          | nil =>
              simp only [List.nil_append] at hcs
              cases hcs
              exact ⟨rfl, rfl, rfl⟩
          | cons y ys =>
              simp only [List.cons_append] at hcs
              cases hcs
              have := hpre x (by simp)
              simp [hx] at this

theorem splitFirstChar_some_unique {p : Char → Bool} {pre₁ pre₂ post₁ post₂ : List Char} {c₁ c₂ : Char}
    (hEq : pre₁ ++ c₁ :: post₁ = pre₂ ++ c₂ :: post₂)
    (hc₁ : p c₁ = true) (hc₂ : p c₂ = true)
    (hpre₁ : ∀ x ∈ pre₁, p x = false) (hpre₂ : ∀ x ∈ pre₂, p x = false) :
    pre₁ = pre₂ ∧ c₁ = c₂ ∧ post₁ = post₂ := by
  have h1 := (splitFirstChar_eq_some_iff p (pre₁ ++ c₁ :: post₁) pre₁ c₁ post₁).mpr ⟨rfl, hc₁, hpre₁⟩
  have h2 := (splitFirstChar_eq_some_iff p (pre₂ ++ c₂ :: post₂) pre₂ c₂ post₂).mpr ⟨rfl, hc₂, hpre₂⟩
  rw [hEq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl, rfl⟩

theorem splitFirstChar_none_vs_some {p : Char → Bool} {cs pre post : List Char} {c : Char}
    (hNone : ∀ x ∈ cs, p x = false)
    (hEq : cs = pre ++ c :: post)
    (hc : p c = true) : False := by
  have := hNone c (by rw [hEq]; simp)
  simp [hc] at this

theorem splitLastChar_eq_none_iff (p : Char → Bool) (cs : List Char) :
    splitLastChar p cs = none ↔ ∀ x ∈ cs, p x = false := by
  induction cs with
  | nil => simp [splitLastChar]
  | cons x xs ih =>
      simp only [splitLastChar]
      cases hxs : splitLastChar p xs with
      | some res =>
          rcases res with ⟨pre', c', post'⟩
          constructor
          · intro h; cases h
          · intro hAll
            have hne : splitLastChar p xs ≠ none := by simp [hxs]
            exact False.elim (hne (ih.mpr fun z hz => hAll z (by simp [hz])))
      | none =>
          have hNo := ih.mp hxs
          cases hx : p x
          · simp only [Bool.false_eq_true, ↓reduceIte, true_iff, List.mem_cons, forall_eq_or_imp]
            exact ⟨hx, hNo⟩
          · simp [hx]

theorem splitLastChar_eq_some_iff (p : Char → Bool) (cs pre : List Char) (c : Char) (post : List Char) :
    splitLastChar p cs = some (pre, c, post) ↔
      cs = pre ++ c :: post ∧ p c = true ∧ ∀ x ∈ post, p x = false := by
  induction cs generalizing pre c post with
  | nil => simp [splitLastChar]
  | cons x xs ih =>
      simp only [splitLastChar]
      cases hxs : splitLastChar p xs with
      | some res =>
          rcases res with ⟨pre', c', post'⟩
          have ih' := (ih pre' c' post').mp hxs
          simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩
            exact ⟨by simp [ih'.1], ih'.2.1, ih'.2.2⟩
          · rintro ⟨hcs, hc, hpost⟩
            cases pre with
            | nil =>
                simp only [List.nil_append] at hcs
                cases hcs
                have hmem : c' ∈ xs := by rw [ih'.1]; simp
                have := hpost c' hmem
                simp [ih'.2.1] at this
            | cons y ys =>
                simp only [List.cons_append] at hcs
                cases hcs
                have hys := (ih ys c post).mpr ⟨rfl, hc, hpost⟩
                rw [hxs] at hys
                cases hys
                exact ⟨rfl, rfl, rfl⟩
      | none =>
          have hNo := (splitLastChar_eq_none_iff p xs).mp hxs
          cases hx : p x
          · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨hcs, hc, _⟩
            cases pre with
            | nil =>
                simp only [List.nil_append] at hcs
                cases hcs
                simp [hc] at hx
            | cons y ys =>
                simp only [List.cons_append] at hcs
                cases hcs
                have := hNo c (by simp)
                simp [hc] at this
          · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl, rfl⟩
              exact ⟨rfl, hx, hNo⟩
            · rintro ⟨hcs, hc, _⟩
              cases pre with
              | nil =>
                  simp only [List.nil_append] at hcs
                  cases hcs
                  exact ⟨rfl, rfl, rfl⟩
              | cons y ys =>
                  simp only [List.cons_append] at hcs
                  cases hcs
                  have := hNo c (by simp)
                  simp [hc] at this

theorem splitLastChar_unique {p : Char → Bool} {pre₁ pre₂ post₁ post₂ : List Char} {c₁ c₂ : Char}
    (hEq : pre₁ ++ c₁ :: post₁ = pre₂ ++ c₂ :: post₂)
    (hc₁ : p c₁ = true) (hc₂ : p c₂ = true)
    (hpost₁ : ∀ x ∈ post₁, p x = false) (hpost₂ : ∀ x ∈ post₂, p x = false) :
    pre₁ = pre₂ ∧ c₁ = c₂ ∧ post₁ = post₂ := by
  have h1 := (splitLastChar_eq_some_iff p (pre₁ ++ c₁ :: post₁) pre₁ c₁ post₁).mpr ⟨rfl, hc₁, hpost₁⟩
  have h2 := (splitLastChar_eq_some_iff p (pre₂ ++ c₂ :: post₂) pre₂ c₂ post₂).mpr ⟨rfl, hc₂, hpost₂⟩
  rw [hEq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl, rfl⟩

theorem splitOnChar_ne_nil (sep : Char) (cs : List Char) :
    splitOnChar sep cs ≠ [] := by
  induction cs with
  | nil => simp [splitOnChar]
  | cons c cs ih =>
      simp only [splitOnChar]
      split
      · simp
      · cases h : splitOnChar sep cs with
        | nil => exact False.elim (ih h)
        | cons _ _ => simp

theorem splitOnChar_no_sep (sep : Char) (cs : List Char) :
    ∀ seg ∈ splitOnChar sep cs, sep ∉ seg := by
  induction cs with
  | nil => simp [splitOnChar]
  | cons c cs ih =>
      simp only [splitOnChar]
      split
      · intro seg hseg
        simp only [List.mem_cons] at hseg
        rcases hseg with rfl | hseg
        · simp
        · exact ih seg hseg
      · next hne =>
        cases h : splitOnChar sep cs with
        | nil => exact False.elim (splitOnChar_ne_nil sep cs h)
        | cons s rest =>
            intro seg hseg
            simp only [List.mem_cons] at hseg
            rcases hseg with rfl | hseg
            · simp only [List.mem_cons, not_or]
              refine ⟨?_, ih s (by rw [h]; simp)⟩
              intro hEq; subst hEq; simp at hne
            · exact ih seg (by rw [h]; simp [hseg])

theorem splitOnChar_intercalate (sep : Char) (cs : List Char) :
    List.intercalate [sep] (splitOnChar sep cs) = cs := by
  induction cs with
  | nil => simp [splitOnChar]
  | cons c cs ih =>
      simp only [splitOnChar]
      by_cases hc : c == sep
      · have hceq : c = sep := eq_of_beq hc
        subst hceq
        simp only [hc, ↓reduceIte]
        have hne := splitOnChar_ne_nil c cs
        cases hsp : splitOnChar c cs with
        | nil => exact False.elim (hne hsp)
        | cons s rest =>
            rw [hsp] at ih
            simpa [List.intercalate_cons_of_ne_nil] using ih
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases h : splitOnChar sep cs with
        | nil => exact False.elim (splitOnChar_ne_nil sep cs h)
        | cons s rest =>
            rw [h] at ih
            cases rest with
            | nil => simpa [List.intercalate, List.intersperse] using ih
            | cons r rs =>
                rw [List.intercalate_cons_of_ne_nil] at ih ⊢
                · simpa using ih
                · simp
                · simp

theorem splitOnChar_of_intercalate (sep : Char) (segs : List (List Char))
    (hne : segs ≠ []) (hnosep : ∀ seg ∈ segs, sep ∉ seg) :
    splitOnChar sep (List.intercalate [sep] segs) = segs := by
  induction segs with
  | nil => exact False.elim (hne rfl)
  | cons seg rest ih =>
      cases rest with
      | nil =>
          simp only [List.intercalate_singleton]
          have hs : sep ∉ seg := hnosep seg (by simp)
          clear ih hne hnosep
          induction seg with
          | nil => simp [splitOnChar]
          | cons c cs ihc =>
              have hne' : (c == sep) = false := by
                cases h : c == sep
                · rfl
                · exact False.elim (hs (by simp [eq_of_beq h]))
              simp only [splitOnChar, hne', Bool.false_eq_true, ↓reduceIte]
              rw [ihc (fun hmem => hs (by simp [hmem]))]
      | cons r rs =>
          have ih' := ih (by simp) (fun s hs => hnosep s (by simp [hs]))
          have hs : sep ∉ seg := hnosep seg (by simp)
          rw [List.intercalate_cons_of_ne_nil]
          · clear ih hne hnosep
            induction seg with
            | nil =>
                simp only [List.nil_append, List.cons_append, splitOnChar, beq_self_eq_true, ↓reduceIte]
                exact congrArg ([] :: ·) ih'
            | cons c cs ihc =>
                have hne' : (c == sep) = false := by
                  cases h : c == sep
                  · rfl
                  · exact False.elim (hs (by simp [eq_of_beq h]))
                simp only [List.cons_append, splitOnChar, hne', Bool.false_eq_true, ↓reduceIte]
                rw [ihc (fun hmem => hs (by simp [hmem]))]
          · simp

theorem intercalate_injective (sep : Char) {segs₁ segs₂ : List (List Char)}
    (hne₁ : segs₁ ≠ []) (hne₂ : segs₂ ≠ [])
    (hns₁ : ∀ s ∈ segs₁, sep ∉ s) (hns₂ : ∀ s ∈ segs₂, sep ∉ s)
    (hEq : List.intercalate [sep] segs₁ = List.intercalate [sep] segs₂) :
    segs₁ = segs₂ := by
  have h1 := splitOnChar_of_intercalate sep segs₁ hne₁ hns₁
  have h2 := splitOnChar_of_intercalate sep segs₂ hne₂ hns₂
  rw [← h1, ← h2, hEq]

end URL
