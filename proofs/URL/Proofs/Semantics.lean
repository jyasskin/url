import URL.Types
import URL.Infra
import URL.Spec.Generated
import URL.UTS46
import URL.Proofs.InfraLemmas

/-!
Semantic Evaluators and Basic Structural Lemmas for `#host-writing` and `#url-writing`.

Bridges the prose-generated grammar ASTs in `URL.Spec.Generated` (`ValidIPv4Derivation`,
`ValidIPv6Derivation`, `ValidHostDerivation`, `ValidOpaqueHostDerivation`, and `ValidURLDerivation`)
to denotational values (`UInt32`, `List UInt16`, `Host`, `URLRecord`) and proves structural/injectivity
properties used across `HostEquiv`, `Equiv`, and `Serializer`.
-/

namespace URL

/-! ## Arithmetic Powers & IPv4 Semantics -/

def pow16 : Nat → Nat := Nat.pow 16
def pow256 : Nat → Nat := Nat.pow 256

theorem pow16_succ (n : Nat) : pow16 (n + 1) = pow16 n * 16 := by
  simp [pow16, Nat.pow_succ]

theorem pow256_succ (n : Nat) : pow256 (n + 1) = pow256 n * 256 := by
  simp [pow256, Nat.pow_succ]

theorem isValidIPv4PartList_props {cs : List Char} (h : isValidIPv4PartList cs = true) :
    cs ≠ [] ∧ cs.all isASCIIDigit = true ∧ (cs.length == 1 || cs.head? != some '0') = true ∧
      parseDecNatList cs ≤ 255 ∧ '.' ∉ cs ∧ (∀ c ∈ cs, isASCII c = true) := by
  simp only [isValidIPv4PartList, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hne, hdig⟩, hlead⟩, hle⟩
  have hne' : cs ≠ [] := by
    intro hn; subst hn; simp at hne
  have hnoDot : '.' ∉ cs := by
    intro hm
    have hd := List.all_eq_true.mp hdig '.' hm
    cases hd
  have hASCII : ∀ c ∈ cs, isASCII c = true := by
    intro c hc
    have ⟨_, h2⟩ := asciiDigit_bounds (List.all_eq_true.mp hdig c hc)
    simp only [isASCII, decide_eq_true_eq]
    omega
  exact ⟨hne', hdig, hlead, hle, hnoDot, hASCII⟩

def ValidIPv4Part.val : ValidIPv4Part → Nat
  | .zero => 0
  | .nonzero d0 rest _ _ _ _ => parseDecNatList (d0 :: rest)

theorem ValidIPv4Part.val_eq_parseDecNatList (p : ValidIPv4Part) :
    p.val = parseDecNatList p.renderList := by
  cases p with
  | zero => decide
  | nonzero d0 rest _ _ _ _ => rfl

theorem ValidIPv4Part.val_le (p : ValidIPv4Part) : p.val ≤ 255 := by
  cases p with
  | zero => decide
  | nonzero d0 rest _ _ _ hle => exact hle

theorem ValidIPv4Part.renderList_ne_nil (p : ValidIPv4Part) : p.renderList ≠ [] := by
  cases p <;> simp [ValidIPv4Part.renderList]

theorem ValidIPv4Part.renderList_all_digits (p : ValidIPv4Part) :
    p.renderList.all isASCIIDigit = true := by
  cases p with
  | zero => decide
  | nonzero d0 rest hd0 _ hrest _ => simp [ValidIPv4Part.renderList, hd0, hrest]

theorem ValidIPv4Part.no_leading_zero (p : ValidIPv4Part) :
    (p.renderList.length == 1 || p.renderList.head? != some '0') = true := by
  cases p with
  | zero => decide
  | nonzero d0 rest _ hne0 _ _ =>
      simp only [ValidIPv4Part.renderList, List.head?_cons, bne_iff_ne, ne_eq, Option.some.injEq,
        Bool.or_eq_true]
      exact Or.inr hne0

theorem ValidIPv4Part.no_dot (p : ValidIPv4Part) : '.' ∉ p.renderList := by
  intro hm
  have hd := List.all_eq_true.mp p.renderList_all_digits '.' hm
  cases hd

theorem ValidIPv4Part.isASCII (p : ValidIPv4Part) : ∀ c ∈ p.renderList, URL.isASCII c = true := by
  intro c hc
  have ⟨_, h2⟩ := asciiDigit_bounds (List.all_eq_true.mp p.renderList_all_digits c hc)
  simp only [URL.isASCII, decide_eq_true_eq]
  omega

theorem ValidIPv4Part.isValid (p : ValidIPv4Part) : isValidIPv4PartList p.renderList = true := by
  have hne : p.renderList.isEmpty = false := by
    cases h : p.renderList with
    | nil => exact False.elim (p.renderList_ne_nil h)
    | cons _ _ => rfl
  simp only [isValidIPv4PartList, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨⟨⟨hne, p.renderList_all_digits⟩, p.no_leading_zero⟩,
    by rw [← p.val_eq_parseDecNatList]; exact p.val_le⟩

def ValidIPv4Part.ofList (cs : List Char) (h : isValidIPv4PartList cs = true) : ValidIPv4Part :=
  match cs, h with
  | [], h => False.elim ((isValidIPv4PartList_props h).1 rfl)
  | d0 :: rest, h =>
      if hzero : d0 = '0' then .zero
      else
        have hprops := isValidIPv4PartList_props h
        have hd : (d0 :: rest).all isASCIIDigit = true := hprops.2.1
        have hd' : isASCIIDigit d0 = true ∧ rest.all isASCIIDigit = true := by
          simpa [List.all_cons, Bool.and_eq_true] using hd
        .nonzero d0 rest hd'.1 hzero hd'.2 hprops.2.2.2.1

theorem ValidIPv4Part.ofList_renderList (cs : List Char) (h : isValidIPv4PartList cs = true) :
    (ValidIPv4Part.ofList cs h).renderList = cs := by
  cases cs with
  | nil => exact False.elim ((isValidIPv4PartList_props h).1 rfl)
  | cons d0 rest =>
      have hprops := isValidIPv4PartList_props h
      unfold ValidIPv4Part.ofList
      by_cases hzero : d0 = '0'
      · subst hzero
        have hlead := hprops.2.2.1
        simp only [List.length_cons, List.head?_cons, bne_self_eq_false, Bool.or_false,
          beq_iff_eq] at hlead
        have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        rfl
      · simp [hzero, ValidIPv4Part.renderList]

theorem ValidIPv4Part.renderList_injective {p q : ValidIPv4Part}
    (h : p.renderList = q.renderList) : p = q := by
  cases p <;> cases q <;> simp [ValidIPv4Part.renderList] at h
  case zero.zero => rfl
  case zero.nonzero d0 _ _ hne0 _ _ => exact False.elim (hne0 h.1.symm)
  case nonzero.zero d0 _ _ hne0 _ _ => exact False.elim (hne0 h.1)
  case nonzero.nonzero =>
      rcases h with ⟨rfl, rfl⟩
      rfl

def ValidIPv4Derivation.eval (d : ValidIPv4Derivation) : UInt32 :=
  UInt32.ofNat (d.p0.val * pow256 3 + d.p1.val * pow256 2 + d.p2.val * pow256 1 + d.p3.val * pow256 0)

def ValidIPv4Derivation.highPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p0.val * 0x100 + d.p1.val)

def ValidIPv4Derivation.lowPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p2.val * 0x100 + d.p3.val)

theorem ValidIPv4Derivation.eval_toNat (d : ValidIPv4Derivation) :
    d.eval.toNat = d.p0.val * pow256 3 + d.p1.val * pow256 2 + d.p2.val * pow256 1 + d.p3.val * pow256 0 := by
  have h0 := d.p0.val_le
  have h1 := d.p1.val_le
  have h2 := d.p2.val_le
  have h3 := d.p3.val_le
  have hp3 : pow256 3 = 16777216 := by decide
  have hp2 : pow256 2 = 65536 := by decide
  have hp1 : pow256 1 = 256 := by decide
  have hp0 : pow256 0 = 1 := by decide
  unfold ValidIPv4Derivation.eval
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
  rw [hp3, hp2, hp1, hp0]
  omega

theorem ValidIPv4Derivation.renderList_eq_intercalate (d : ValidIPv4Derivation) :
    d.renderList = List.intercalate ['.'] [d.p0.renderList, d.p1.renderList, d.p2.renderList, d.p3.renderList] := by
  simp [ValidIPv4Derivation.renderList, List.intercalate, List.append_assoc]

theorem ValidIPv4Derivation.renderList_injective {d₁ d₂ : ValidIPv4Derivation}
    (h : d₁.renderList = d₂.renderList) : d₁ = d₂ := by
  have hsplit := congrArg (splitOnChar '.') h
  rw [d₁.renderList_eq_intercalate, d₂.renderList_eq_intercalate] at hsplit
  rw [splitOnChar_of_intercalate '.' _ (by simp) (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ValidIPv4Part.no_dot _),
    splitOnChar_of_intercalate '.' _ (by simp) (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ValidIPv4Part.no_dot _)] at hsplit
  simp only [List.cons.injEq, and_true] at hsplit
  rcases hsplit with ⟨hp0, hp1, hp2, hp3⟩
  cases d₁; cases d₂
  simp only [ValidIPv4Derivation.mk.injEq]
  exact ⟨ValidIPv4Part.renderList_injective hp0, ValidIPv4Part.renderList_injective hp1,
    ValidIPv4Part.renderList_injective hp2, ValidIPv4Part.renderList_injective hp3⟩

theorem ValidIPv4Derivation.render_injective {d₁ d₂ : ValidIPv4Derivation}
    (h : d₁.render = d₂.render) : d₁ = d₂ :=
  ValidIPv4Derivation.renderList_injective (by simpa [ValidIPv4Derivation.render] using congrArg String.toList h)

/-! ## IPv6 Semantics -/

private theorem hexDigitVal_lt_16 {c : Char} : hexDigitVal c < 16 := by
  unfold hexDigitVal
  split
  · next hd => have := asciiDigit_bounds hd; omega
  · split
    · next hu =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
      omega
    · split
      · next hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
        omega
      · omega

theorem parseHexNatList_foldl_lt (cs : List Char) (acc : Nat) :
    cs.foldl (fun a c => a * 16 + hexDigitVal c) acc < (acc + 1) * 16 ^ cs.length := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hc : hexDigitVal c < 16 := hexDigitVal_lt_16
      have hlt := ih (acc * 16 + hexDigitVal c)
      have h1 : acc * 16 + hexDigitVal c + 1 ≤ (acc + 1) * 16 := by omega
      have hmul := Nat.mul_le_mul_right (16 ^ cs.length) h1
      rw [Nat.pow_succ', ← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le hlt hmul

theorem isValidIPv6PieceList_props {cs : List Char} (h : isValidIPv6PieceList cs = true) :
    cs ≠ [] ∧ cs.all isASCIIHexDigit = true ∧ cs.length ≤ 4 ∧
      (cs.length == 1 || cs.head? != some '0') = true ∧ parseHexNatList cs ≤ 0xffff := by
  simp only [isValidIPv6PieceList, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hne, hhex⟩, hlen⟩, hlead⟩
  have hne' : cs ≠ [] := by
    intro hn; subst hn; simp at hne
  have hle : parseHexNatList cs ≤ 0xffff := by
    unfold parseHexNatList
    have hlt := parseHexNatList_foldl_lt cs 0
    have hp : 16 ^ cs.length ≤ 16 ^ 4 := Nat.pow_le_pow_right (by omega) hlen
    have hp4 : 16 ^ 4 = 65536 := by decide
    omega
  exact ⟨hne', hhex, hlen, hlead, hle⟩

def ValidIPv6Piece.val : ValidIPv6Piece → UInt16
  | .zero => 0
  | .nonzero d0 rest _ _ _ _ _ => UInt16.ofNat (parseHexNatList (d0 :: rest))

theorem ValidIPv6Piece.val_eq_parseHexNatList (p : ValidIPv6Piece) :
    p.val = UInt16.ofNat (parseHexNatList p.renderList) := by
  cases p with
  | zero => decide
  | nonzero => rfl

theorem ValidIPv6Piece.val_toNat (p : ValidIPv6Piece) :
    p.val.toNat = parseHexNatList p.renderList := by
  cases p with
  | zero => decide
  | nonzero d0 rest _ _ _ _ hle =>
      simp only [ValidIPv6Piece.val, ValidIPv6Piece.renderList, UInt16.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)

theorem ValidIPv6Piece.renderList_props (p : ValidIPv6Piece) :
    p.renderList ≠ [] ∧ p.renderList.all isASCIIHexDigit = true ∧ p.renderList.length ≤ 4 ∧
      (p.renderList.length == 1 || p.renderList.head? != some '0') = true ∧
      ':' ∉ p.renderList ∧ (∀ c ∈ p.renderList, isASCII c = true) := by
  have hHexProps : ∀ cs : List Char, cs.all isASCIIHexDigit = true →
      ':' ∉ cs ∧ ∀ c ∈ cs, isASCII c = true := by
    intro cs hcs
    constructor
    · intro hm
      have hd := List.all_eq_true.mp hcs ':' hm
      cases hd
    · intro c hc
      have hh := List.all_eq_true.mp hcs c hc
      simp only [isASCIIHexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
      simp only [isASCII, decide_eq_true_eq]
      rcases hh with ((hd | hu) | hl)
      · have := asciiDigit_bounds hd; omega
      · omega
      · omega
  cases p with
  | zero =>
      refine ⟨by simp [ValidIPv6Piece.renderList], by decide, by decide, by decide, by decide, ?_⟩
      intro c hc; simp [ValidIPv6Piece.renderList] at hc; subst hc; decide
  | nonzero d0 rest hd0 hne0 hrest hlen _ =>
      have hall : (d0 :: rest).all isASCIIHexDigit = true := by simp [hd0, hrest]
      have ⟨hncol, hascii⟩ := hHexProps (d0 :: rest) hall
      refine ⟨by simp [ValidIPv6Piece.renderList], hall, hlen, ?_, hncol, hascii⟩
      simp only [ValidIPv6Piece.renderList, List.head?_cons, bne_iff_ne, ne_eq, Option.some.injEq,
        Bool.or_eq_true]
      exact Or.inr hne0

theorem ValidIPv6Piece.isValid (p : ValidIPv6Piece) : isValidIPv6PieceList p.renderList = true := by
  have hp := p.renderList_props
  have hne : (!p.renderList.isEmpty) = true := by
    cases h : p.renderList with
    | nil => exact False.elim (hp.1 h)
    | cons _ _ => rfl
  simp [isValidIPv6PieceList, hne, hp.2.1, hp.2.2.1, hp.2.2.2.1]

def ValidIPv6Piece.ofList (cs : List Char) (h : isValidIPv6PieceList cs = true) : ValidIPv6Piece :=
  match cs, h with
  | [], h => False.elim ((isValidIPv6PieceList_props h).1 rfl)
  | d0 :: rest, h =>
      if hzero : d0 = '0' then .zero
      else
        have hprops := isValidIPv6PieceList_props h
        have hall := hprops.2.1
        have hall' : isASCIIHexDigit d0 = true ∧ rest.all isASCIIHexDigit = true := by
          simpa [List.all_cons, Bool.and_eq_true] using hall
        .nonzero d0 rest hall'.1 hzero hall'.2 hprops.2.2.1 hprops.2.2.2.2

theorem ValidIPv6Piece.ofList_renderList (cs : List Char) (h : isValidIPv6PieceList cs = true) :
    (ValidIPv6Piece.ofList cs h).renderList = cs := by
  cases cs with
  | nil => exact False.elim ((isValidIPv6PieceList_props h).1 rfl)
  | cons d0 rest =>
      have hprops := isValidIPv6PieceList_props h
      unfold ValidIPv6Piece.ofList
      by_cases hzero : d0 = '0'
      · subst hzero
        have hlead := hprops.2.2.2.1
        simp only [List.length_cons, List.head?_cons, bne_self_eq_false, Bool.or_false,
          beq_iff_eq] at hlead
        have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        rfl
      · simp [hzero, ValidIPv6Piece.renderList]

theorem ValidIPv6Piece.renderList_injective {p q : ValidIPv6Piece}
    (h : p.renderList = q.renderList) : p = q := by
  cases p <;> cases q <;> simp [ValidIPv6Piece.renderList] at h
  case zero.zero => rfl
  case zero.nonzero _ _ _ hne0 _ _ _ => exact False.elim (hne0 h.1.symm)
  case nonzero.zero _ _ _ hne0 _ _ _ => exact False.elim (hne0 h.1)
  case nonzero.nonzero =>
      rcases h with ⟨rfl, rfl⟩
      rfl

def ValidIPv6PiecesDerivation.vals (d : ValidIPv6PiecesDerivation) : List UInt16 :=
  d.pieces.map ValidIPv6Piece.val

theorem ValidIPv6PiecesDerivation.vals_length (d : ValidIPv6PiecesDerivation) :
    d.vals.length = d.effectiveLength := by
  simp [ValidIPv6PiecesDerivation.vals, ValidIPv6PiecesDerivation.effectiveLength]

def ValidIPv6PiecesAndIPv4Derivation.vals : ValidIPv6PiecesAndIPv4Derivation → List UInt16
  | .withPieces pre v4 => pre.vals ++ [v4.highPiece, v4.lowPiece]
  | .ipv4Only v4 => [v4.highPiece, v4.lowPiece]

theorem ValidIPv6PiecesAndIPv4Derivation.vals_length (d : ValidIPv6PiecesAndIPv4Derivation) :
    d.vals.length = d.effectiveLength := by
  cases d <;> simp [ValidIPv6PiecesAndIPv4Derivation.vals,
    ValidIPv6PiecesAndIPv4Derivation.effectiveLength, ValidIPv6PiecesDerivation.vals_length]

def IPv6CompressedTail.vals : IPv6CompressedTail → List UInt16
  | .none => []
  | .pieces ps => ps.vals
  | .piecesAndIPv4 pv4 => pv4.vals

theorem IPv6CompressedTail.vals_length (t : IPv6CompressedTail) :
    t.vals.length = t.effectiveLength := by
  cases t with
  | none => rfl
  | pieces ps => exact ps.vals_length
  | piecesAndIPv4 pv4 => exact pv4.vals_length

def ValidIPv6Derivation.eval : ValidIPv6Derivation → List UInt16
  | .fullPieces ps _ => ps.vals
  | .fullPiecesAndIPv4 pv4 _ => pv4.vals
  | .compressed pre post _ =>
      let preVals := match pre with | none => [] | some p => p.vals
      let zeros := List.replicate (8 - (preVals.length + post.vals.length)) (0 : UInt16)
      preVals ++ zeros ++ post.vals

theorem ValidIPv6Derivation.eval_length (d : ValidIPv6Derivation) : d.eval.length = 8 := by
  cases d with
  | fullPieces ps hlen =>
      simpa [ValidIPv6Derivation.eval, ps.vals_length] using hlen
  | fullPiecesAndIPv4 pv4 hlen =>
      simpa [ValidIPv6Derivation.eval, pv4.vals_length] using hlen
  | compressed pre post hlen =>
      simp only [ValidIPv6Derivation.eval, List.length_append, List.length_replicate]
      cases pre with
      | none =>
          simp only [List.length_nil, Nat.zero_add] at hlen ⊢
          rw [post.vals_length]
          have hle : post.effectiveLength ≤ 7 := by simpa using hlen
          omega
      | some p =>
          rw [p.vals_length, post.vals_length]
          have hle : p.effectiveLength + post.effectiveLength ≤ 7 := by simpa using hlen
          omega

/-! ## Domain, Host, and Opaque-Host Semantics -/

def ValidDomainDerivation.ascii {toASCII : ToASCIIFn} (d : ValidDomainDerivation toASCII) : String :=
  (toASCII d.domain true).getD ""

theorem ValidDomainDerivation.props {uts : UTS46} (d : ValidDomainDerivation uts.toASCII) :
    ∃ dom : String,
      uts.toASCII d.domain true = some dom ∧
      d.ascii = dom ∧
      endsInNumber dom = false ∧
      dom ≠ "" ∧
      isASCIIString dom = true ∧
      (∀ c ∈ dom.toList, isForbiddenDomainCP c = false) ∧
      (∀ c ∈ d.domain.toList, isStrictDomainDelimiter c = false) ∧
      (domainParser uts.toASCII d.domain false = { value := some dom, errors := [] }) := by
  have hv := d.valid
  unfold isValidDomain domainParser at hv
  simp only [↓reduceIte] at hv
  have hex : ∃ dom, uts.toASCII d.domain true = some dom := by
    cases h : uts.toASCII d.domain true with
    | none => simp [h] at hv
    | some dom => exact ⟨dom, rfl⟩
  rcases hex with ⟨dom, hto⟩
  simp only [hto] at hv
  have hne_end : endsInNumber dom = false := by
    simpa [Bool.not_eq_true'] using hv
  have hsv := uts.strict_valid d.domain dom hto
  have hnd := uts.strict_no_delimiters d.domain dom hto
  have hascii : d.ascii = dom := by simp [ValidDomainDerivation.ascii, hto]
  have hdp : domainParser uts.toASCII d.domain false = { value := some dom, errors := [] } := by
    unfold domainParser
    simp only [hto, Option.isNone_some, ↓reduceIte, Bool.false_eq_true]
    by_cases hA : isASCIIString d.domain = true
    · have hlow := uts.strict_ascii_eq_lower d.domain dom hA hto
      have hemp : (dom == "") = false := beq_false_of_ne hsv.1
      have hforb : dom.toList.any isForbiddenDomainCP = false := by
        cases h : dom.toList.any isForbiddenDomainCP with
        | false => rfl
        | true =>
            rcases List.any_eq_true.mp h with ⟨c, hc, hfc⟩
            exact False.elim (Bool.noConfusion (hfc.symm.trans (hsv.2.2 c hc)))
      simp only [hA, ↓reduceIte, ← hlow, hemp, hforb, Bool.or_self, Bool.false_eq_true]
    · have hA' : isASCIIString d.domain = false := Bool.eq_false_iff.mpr hA
      have hrel := uts.strict_implies_relaxed d.domain dom hA' hto
      have hemp : (dom == "") = false := beq_false_of_ne hsv.1
      have hforb : dom.toList.any isForbiddenDomainCP = false := by
        cases h : dom.toList.any isForbiddenDomainCP with
        | false => rfl
        | true =>
            rcases List.any_eq_true.mp h with ⟨c, hc, hfc⟩
            exact False.elim (Bool.noConfusion (hfc.symm.trans (hsv.2.2 c hc)))
      simp only [hA', Bool.false_eq_true, ↓reduceIte, hrel, hemp, hforb, Bool.or_self]
  exact ⟨dom, hto, hascii, hne_end, hsv.1, hsv.2.1, hsv.2.2, hnd, hdp⟩

def evalHostGrammar {toASCII : ToASCIIFn} : ValidHostDerivation toASCII → Host
  | .domain d => Host.domain d.ascii
  | .ipv4 d => Host.ipv4 d.eval
  | .ipv6 d => Host.ipv6 d.eval

def evalOpaqueHostGrammar : ValidOpaqueHostDerivation → Host
  | .units us _ _ => Host.opaque (utf8PercentEncodeString inC0EncodeSet (renderURLUnits us))
  | .ipv6 d => Host.ipv6 d.eval

def evalOpaqueHostAndPort : ValidOpaqueHostAndPort → Host × Option UInt16
  | .empty => (Host.empty, none)
  | .hostPort oh _ => (evalOpaqueHostGrammar oh, none)

abbrev renderHost {toASCII : ToASCIIFn} (h : ValidHostDerivation toASCII) : String := h.render
abbrev renderOpaqueHost (h : ValidOpaqueHostDerivation) : String := h.render

/-! ## URL Scheme, Port, URL Units, and Path Segments Semantics -/

def ValidURLScheme.lower (s : ValidURLScheme) : String :=
  asciiLowercase s.scheme

theorem isURLSchemeString_chars {s : String} (h : isURLSchemeString s = true) :
    s.toList ≠ [] ∧
      (match s.toList with | [] => False | c :: _ => isASCIIAlpha c = true) ∧
      (∀ c ∈ s.toList, (isASCIIAlnum c || c == '+' || c == '-' || c == '.') = true ∧
        c ≠ ':' ∧ c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ isASCII c = true) := by
  unfold isURLSchemeString at h
  cases hcs : s.toList with
  | nil => simp [hcs] at h
  | cons c0 rest =>
      simp only [hcs, Bool.and_eq_true, List.all_eq_true] at h
      have hc0_alnum : isASCIIAlnum c0 = true := by simp [isASCIIAlnum, h.1]
      have hprop : ∀ c, (isASCIIAlnum c || c == '+' || c == '-' || c == '.') = true →
          c ≠ ':' ∧ c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ isASCII c = true := by
        intro c hc
        have hascii_of : (isASCIIAlnum c || c == '+' || c == '-' || c == '.') = true → isASCII c = true := by
          intro hh
          simp only [Bool.or_eq_true, isASCIIAlnum, isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha,
            isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
          simp only [isASCII, decide_eq_true_eq]
          rcases hh with ((((hu | hl) | hd) | rfl) | rfl) | rfl <;> first | omega | decide
        have ha : isASCII c = true := hascii_of hc
        refine ⟨?_, ?_, ?_, ?_, ha⟩
        · intro heq; subst heq; cases hc
        · intro heq; subst heq; cases hc
        · intro heq; subst heq; cases hc
        · intro heq; subst heq; cases hc
      refine ⟨by simp, by simp [h.1], fun c hc => ?_⟩
      have hm : (isASCIIAlnum c || c == '+' || c == '-' || c == '.') = true := by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hrest
        · simp [hc0_alnum]
        · exact h.2 c hrest
      exact ⟨hm, hprop c hm⟩

def ValidURLPort.toOptNat : ValidURLPort → Option UInt16
  | .empty => none
  | .digits cs _ _ _ => some (UInt16.ofNat (parseDecNatList cs))

def normalizePort (scheme : String) (p? : Option ValidURLPort) : Option UInt16 :=
  match p?.bind ValidURLPort.toOptNat with
  | none => none
  | some p => if some p == defaultPort scheme then none else some p

theorem ValidURLPort.renderList_chars (p : ValidURLPort) :
    ∀ c ∈ p.renderList, isASCIIDigit c = true ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ ':' := by
  intro c hc
  cases p with
  | empty => simp [ValidURLPort.renderList] at hc
  | digits cs _ hdig _ =>
      have hd := List.all_eq_true.mp hdig c hc
      refine ⟨hd, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro he; subst he; cases hd)

theorem ValidURLPort.renderList_injective {p₁ p₂ : ValidURLPort}
    (h : p₁.renderList = p₂.renderList) : p₁ = p₂ := by
  cases p₁ <;> cases p₂ <;> simp [ValidURLPort.renderList] at h
  case empty.empty => rfl
  case empty.digits hne _ _ => exact False.elim (hne h)
  case digits.empty hne _ _ => exact False.elim (hne h)
  case digits.digits => subst h; rfl

theorem optPort_renderList_injective {p₁? p₂? : Option ValidURLPort}
    (h : (p₁?.map (fun p => ':' :: p.renderList) |>.getD []) =
         (p₂?.map (fun p => ':' :: p.renderList) |>.getD [])) : p₁? = p₂? := by
  cases p₁? <;> cases p₂? <;> simp at h
  · rfl
  · rename_i p1 p2
    exact congrArg some (ValidURLPort.renderList_injective h)

theorem validURLUnits_renderList_injective {excl : Char → Bool} {u₁ u₂ : ValidURLUnits excl}
    (h : u₁.renderList = u₂.renderList) : u₁ = u₂ := by
  have hu := urlUnits_render_injective u₁.valid u₂.valid h
  cases u₁; cases u₂; simp only [ValidURLUnits.mk.injEq]; exact hu

theorem validURLUnits_chars_str {excl : Char → Bool} (u : ValidURLUnits excl) :
    ∀ c ∈ u.render.toList, c ≠ '#' ∧ c ≠ '\\' ∧ (excl c = false ∨ c = '%') := by
  have hc := validURLUnits_chars u
  intro c hm
  have hm' : c ∈ u.renderList := by
    simpa [ValidURLUnits.render, renderURLUnits, ValidURLUnits.renderList] using hm
  by_cases hpc : c = '%'
  · subst hpc
    exact ⟨by decide, by decide, Or.inr rfl⟩
  · have hp := hc c hm' hpc
    have huc := hp.1
    refine ⟨?_, ?_, Or.inl hp.2⟩ <;> (intro he; subst he; cases huc)

theorem isURLQueryExcluded_eq_false (c : Char) : isURLQueryExcluded c = false := rfl
theorem isURLFragmentExcluded_eq_false (c : Char) : isURLFragmentExcluded c = false := rfl

private theorem asciiLowerChar_eq_dot {c : Char} (h : asciiLowerChar c = '.') : c = '.' := by
  unfold asciiLowerChar at h
  split at h
  · next hup =>
    have : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A := by
      simpa [isASCIIUpperAlpha, Bool.and_eq_true, decide_eq_true_eq] using hup
    have hnat := congrArg Char.toNat h
    rw [char_ofNat_toNat_lt (Or.inl (by omega))] at hnat
    have hdot : ('.' : Char).toNat = 0x2E := rfl
    omega
  · exact h

private theorem asciiLowerChar_eq_pct {c : Char} (h : asciiLowerChar c = '%') : c = '%' := by
  unfold asciiLowerChar at h
  split at h
  · next hup =>
    have : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A := by
      simpa [isASCIIUpperAlpha, Bool.and_eq_true, decide_eq_true_eq] using hup
    have hnat := congrArg Char.toNat h
    rw [char_ofNat_toNat_lt (Or.inl (by omega))] at hnat
    have hpct : ('%' : Char).toNat = 0x25 := rfl
    omega
  · exact h

private theorem asciiLowerChar_eq_two {c : Char} (h : asciiLowerChar c = '2') : c = '2' := by
  unfold asciiLowerChar at h
  split at h
  · next hup =>
    have : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A := by
      simpa [isASCIIUpperAlpha, Bool.and_eq_true, decide_eq_true_eq] using hup
    have hnat := congrArg Char.toNat h
    rw [char_ofNat_toNat_lt (Or.inl (by omega))] at hnat
    have h2 : ('2' : Char).toNat = 0x32 := rfl
    omega
  · exact h

private theorem asciiLowerChar_eq_e {c : Char} (h : asciiLowerChar c = 'e') : c = 'e' ∨ c = 'E' := by
  unfold asciiLowerChar at h
  split at h
  · next hup =>
    have : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A := by
      simpa [isASCIIUpperAlpha, Bool.and_eq_true, decide_eq_true_eq] using hup
    have hnat := congrArg Char.toNat h
    rw [char_ofNat_toNat_lt (Or.inl (by omega))] at hnat
    have he : ('e' : Char).toNat = 0x65 := rfl
    have hE : ('E' : Char).toNat = 0x45 := rfl
    exact Or.inr (Char.toNat_inj.mp (by rw [hE]; omega))
  · exact Or.inl h

theorem singleDotSegment_eq_cases {s : String} (h : isSingleDotSegment s = true) :
    s = "." ∨ s = "%2e" ∨ s = "%2E" := by
  unfold isSingleDotSegment at h
  have hcas : asciiLowercase s = "." ∨ asciiLowercase s = "%2e" := by
    simpa [Bool.or_eq_true, beq_iff_eq] using h
  rcases hcas with he | he
  · have hlst := congrArg String.toList he
    simp only [asciiLowercase, String.toList_ofList, show ("." : String).toList = ['.'] from rfl] at hlst
    cases hcs : s.toList with
    | nil => simp [hcs] at hlst
    | cons a rest =>
        cases rest with
        | cons _ _ => simp [hcs] at hlst
        | nil =>
            rw [hcs] at hlst
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlst
            have ha := asciiLowerChar_eq_dot hlst
            subst ha
            left
            exact string_ext_list hcs
  · have hlst := congrArg String.toList he
    simp only [asciiLowercase, String.toList_ofList,
      show ("%2e" : String).toList = ['%', '2', 'e'] from rfl] at hlst
    match hcs : s.toList with
    | [a, b, c] =>
        rw [hcs] at hlst
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlst
        have ha := asciiLowerChar_eq_pct hlst.1
        have hb := asciiLowerChar_eq_two hlst.2.1
        rcases asciiLowerChar_eq_e hlst.2.2 with rfl | rfl <;>
        · subst ha; subst hb
          have hs : s = String.ofList _ := string_ext_list (by simpa using hcs)
          first | (right; left; exact hs) | (right; right; exact hs)
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
        rw [hcs] at hlst
        simp at hlst

theorem singleDot_validUnits {s : String} (h : isSingleDotSegment s = true) :
    ∃ u : List URLUnit, parseURLUnitsList isURLPathSegmentExcluded s.toList = some u ∧
      ∀ x ∈ u, x.valid isURLPathSegmentExcluded = true := by
  rcases singleDotSegment_eq_cases h with rfl | rfl | rfl
  · exact ⟨[.cp '.'], by decide, by decide⟩
  · exact ⟨[.pct '2' 'e'], by decide, by decide⟩
  · exact ⟨[.pct '2' 'E'], by decide, by decide⟩

private theorem map_asciiLower_2 {s : List Char} {x0 x1 : Char}
    (h : s.map asciiLowerChar = [x0, x1]) :
    ∃ a b, s = [a, b] ∧ asciiLowerChar a = x0 ∧ asciiLowerChar b = x1 := by
  cases s with
  | nil => simp at h
  | cons a t0 =>
      cases t0 with
      | nil => simp at h
      | cons b t1 =>
          cases t1 with
          | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
              exact ⟨a, b, rfl, h.1, h.2⟩
          | cons _ _ => simp at h

private theorem map_asciiLower_4 {s : List Char} {x0 x1 x2 x3 : Char}
    (h : s.map asciiLowerChar = [x0, x1, x2, x3]) :
    ∃ a b c d, s = [a, b, c, d] ∧
      asciiLowerChar a = x0 ∧ asciiLowerChar b = x1 ∧
      asciiLowerChar c = x2 ∧ asciiLowerChar d = x3 := by
  cases s with
  | nil => simp at h
  | cons a t0 => cases t0 with
    | nil => simp at h
    | cons b t1 => cases t1 with
      | nil => simp at h
      | cons c t2 => cases t2 with
        | nil => simp at h
        | cons d t3 => cases t3 with
          | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
              exact ⟨a, b, c, d, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
          | cons _ _ => simp at h

private theorem map_asciiLower_6 {s : List Char} {x0 x1 x2 x3 x4 x5 : Char}
    (h : s.map asciiLowerChar = [x0, x1, x2, x3, x4, x5]) :
    ∃ a b c d e f, s = [a, b, c, d, e, f] ∧
      asciiLowerChar a = x0 ∧ asciiLowerChar b = x1 ∧ asciiLowerChar c = x2 ∧
      asciiLowerChar d = x3 ∧ asciiLowerChar e = x4 ∧ asciiLowerChar f = x5 := by
  cases s with
  | nil => simp at h
  | cons a t0 => cases t0 with
    | nil => simp at h
    | cons b t1 => cases t1 with
      | nil => simp at h
      | cons c t2 => cases t2 with
        | nil => simp at h
        | cons d t3 => cases t3 with
          | nil => simp at h
          | cons e t4 => cases t4 with
            | nil => simp at h
            | cons f t5 => cases t5 with
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
                  exact ⟨a, b, c, d, e, f, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
              | cons _ _ => simp at h

private theorem doubleDot_chars_eq {s : String} (h : isDoubleDotSegment s = true) :
    s = ".." ∨ s = ".%2e" ∨ s = ".%2E" ∨ s = "%2e." ∨ s = "%2E." ∨
      s = "%2e%2e" ∨ s = "%2e%2E" ∨ s = "%2E%2e" ∨ s = "%2E%2E" := by
  unfold isDoubleDotSegment at h
  have hcas : asciiLowercase s = ".." ∨ asciiLowercase s = ".%2e" ∨
      asciiLowercase s = "%2e." ∨ asciiLowercase s = "%2e%2e" := by
    simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h
  rcases hcas with heq | heq | heq | heq
  · have hlst : s.toList.map asciiLowerChar = ['.', '.'] := by
      simpa [asciiLowercase] using congrArg String.toList heq
    rcases map_asciiLower_2 hlst with ⟨a, b, hcs, ha, hb⟩
    have ha' := asciiLowerChar_eq_dot ha
    have hb' := asciiLowerChar_eq_dot hb
    subst ha'; subst hb'
    exact Or.inl (string_ext_list (by simpa using hcs))
  · have hlst : s.toList.map asciiLowerChar = ['.', '%', '2', 'e'] := by
      simpa [asciiLowercase] using congrArg String.toList heq
    rcases map_asciiLower_4 hlst with ⟨a, b, c, d, hcs, ha, hb, hc, hd⟩
    have ha' := asciiLowerChar_eq_dot ha
    have hb' := asciiLowerChar_eq_pct hb
    have hc' := asciiLowerChar_eq_two hc
    subst ha'; subst hb'; subst hc'
    rcases asciiLowerChar_eq_e hd with rfl | rfl
    · exact Or.inr (Or.inl (string_ext_list (by simpa using hcs)))
    · exact Or.inr (Or.inr (Or.inl (string_ext_list (by simpa using hcs))))
  · have hlst : s.toList.map asciiLowerChar = ['%', '2', 'e', '.'] := by
      simpa [asciiLowercase] using congrArg String.toList heq
    rcases map_asciiLower_4 hlst with ⟨a, b, c, d, hcs, ha, hb, hc, hd⟩
    have ha' := asciiLowerChar_eq_pct ha
    have hb' := asciiLowerChar_eq_two hb
    have hd' := asciiLowerChar_eq_dot hd
    subst ha'; subst hb'; subst hd'
    rcases asciiLowerChar_eq_e hc with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (string_ext_list (by simpa using hcs)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (string_ext_list (by simpa using hcs))))))
  · have hlst : s.toList.map asciiLowerChar = ['%', '2', 'e', '%', '2', 'e'] := by
      simpa [asciiLowercase] using congrArg String.toList heq
    rcases map_asciiLower_6 hlst with ⟨a, b, c, d, e, f, hcs, ha, hb, hc, hd, he', hf⟩
    have ha' := asciiLowerChar_eq_pct ha
    have hb' := asciiLowerChar_eq_two hb
    have hd' := asciiLowerChar_eq_pct hd
    have he'' := asciiLowerChar_eq_two he'
    subst ha'; subst hb'; subst hd'; subst he''
    rcases asciiLowerChar_eq_e hc with rfl | rfl <;> rcases asciiLowerChar_eq_e hf with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (string_ext_list (by simpa using hcs)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (string_ext_list (by simpa using hcs))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (string_ext_list (by simpa using hcs)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (string_ext_list (by simpa using hcs)))))))))

private theorem validUnit_dot : URLUnit.valid isURLPathSegmentExcluded (.cp '.') = true := by decide
private theorem validUnit_pct2e : URLUnit.valid isURLPathSegmentExcluded (.pct '2' 'e') = true := by decide
private theorem validUnit_pct2E : URLUnit.valid isURLPathSegmentExcluded (.pct '2' 'E') = true := by decide

private theorem validUnits_of_pair {a b : URLUnit}
    (ha : URLUnit.valid isURLPathSegmentExcluded a = true)
    (hb : URLUnit.valid isURLPathSegmentExcluded b = true)
    {s : String} (hs : renderURLUnitsList [a, b] = s.toList) :
    ∃ u : List URLUnit, parseURLUnitsList isURLPathSegmentExcluded s.toList = some u ∧
      ∀ x ∈ u, x.valid isURLPathSegmentExcluded = true := by
  refine ⟨[a, b], ?_, ?_⟩
  · rw [← hs]
    exact parseURLUnitsList_render isURLPathSegmentExcluded [a, b] (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption

theorem doubleDot_validUnits {s : String} (h : isDoubleDotSegment s = true) :
    ∃ u : List URLUnit, parseURLUnitsList isURLPathSegmentExcluded s.toList = some u ∧
      ∀ x ∈ u, x.valid isURLPathSegmentExcluded = true := by
  rcases doubleDot_chars_eq h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validUnits_of_pair validUnit_dot validUnit_dot rfl
  · exact validUnits_of_pair validUnit_dot validUnit_pct2e rfl
  · exact validUnits_of_pair validUnit_dot validUnit_pct2E rfl
  · exact validUnits_of_pair validUnit_pct2e validUnit_dot rfl
  · exact validUnits_of_pair validUnit_pct2E validUnit_dot rfl
  · exact validUnits_of_pair validUnit_pct2e validUnit_pct2e rfl
  · exact validUnits_of_pair validUnit_pct2e validUnit_pct2E rfl
  · exact validUnits_of_pair validUnit_pct2E validUnit_pct2e rfl
  · exact validUnits_of_pair validUnit_pct2E validUnit_pct2E rfl

theorem singleDot_not_doubleDot {s : String} (h1 : isSingleDotSegment s = true) :
    isDoubleDotSegment s = false := by
  rcases singleDotSegment_eq_cases h1 with rfl | rfl | rfl <;> decide

def ValidURLPathSegment.toUnits : ValidURLPathSegment → ValidURLUnits isURLPathSegmentExcluded
  | .regular u _ _ => u
  | .singleDot s h =>
      let res := parseURLUnitsList isURLPathSegmentExcluded s.toList
      match hres : res with
      | some us => ⟨us, (parseURLUnitsList_of_valid isURLPathSegmentExcluded s.toList us hres).1⟩
      | none => False.elim (by
          rcases singleDot_validUnits h with ⟨u, hu, _⟩
          change parseURLUnitsList isURLPathSegmentExcluded s.toList = none at hres
          rw [hu] at hres; cases hres)
  | .doubleDot s h =>
      let res := parseURLUnitsList isURLPathSegmentExcluded s.toList
      match hres : res with
      | some us => ⟨us, (parseURLUnitsList_of_valid isURLPathSegmentExcluded s.toList us hres).1⟩
      | none => False.elim (by
          rcases doubleDot_validUnits h with ⟨u, hu, _⟩
          change parseURLUnitsList isURLPathSegmentExcluded s.toList = none at hres
          rw [hu] at hres; cases hres)

theorem ValidURLPathSegment.toUnits_renderList (seg : ValidURLPathSegment) :
    seg.toUnits.renderList = seg.renderList := by
  cases seg with
  | regular _ _ _ => rfl
  | singleDot s h =>
      simp only [ValidURLPathSegment.toUnits, ValidURLPathSegment.renderList, ValidURLUnits.renderList]
      split
      · rename_i us hres
        exact (parseURLUnitsList_of_valid isURLPathSegmentExcluded s.toList us hres).2
      · rename_i hres
        rcases singleDot_validUnits h with ⟨u, hu, _⟩
        change parseURLUnitsList isURLPathSegmentExcluded s.toList = none at hres
        rw [hu] at hres; cases hres
  | doubleDot s h =>
      simp only [ValidURLPathSegment.toUnits, ValidURLPathSegment.renderList, ValidURLUnits.renderList]
      split
      · rename_i us hres
        exact (parseURLUnitsList_of_valid isURLPathSegmentExcluded s.toList us hres).2
      · rename_i hres
        rcases doubleDot_validUnits h with ⟨u, hu, _⟩
        change parseURLUnitsList isURLPathSegmentExcluded s.toList = none at hres
        rw [hu] at hres; cases hres

def ValidURLPathSegment.ofUnits (u : ValidURLUnits isURLPathSegmentExcluded) : ValidURLPathSegment :=
  if hs : isSingleDotSegment u.render = true then .singleDot u.render hs
  else if hd : isDoubleDotSegment u.render = true then .doubleDot u.render hd
  else .regular u (by simp [hs]) (by simp [hd])

theorem ValidURLPathSegment.ofUnits_renderList (u : ValidURLUnits isURLPathSegmentExcluded) :
    (ValidURLPathSegment.ofUnits u).renderList = u.renderList := by
  unfold ValidURLPathSegment.ofUnits
  split
  · simp [ValidURLPathSegment.renderList, ValidURLUnits.render, renderURLUnits, ValidURLUnits.renderList]
  · split
    · simp [ValidURLPathSegment.renderList, ValidURLUnits.render, renderURLUnits, ValidURLUnits.renderList]
    · rfl

theorem validURLPathSegment_chars (seg : ValidURLPathSegment) :
    ∀ c ∈ seg.renderList, c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' := by
  intro c hc
  rw [← seg.toUnits_renderList] at hc
  by_cases hpc : c = '%'
  · subst hpc; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hp := validURLUnits_chars seg.toUnits c hc hpc
    have huc := hp.1
    have hex := hp.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he; subst he; cases hex
    · intro he; subst he; cases huc
    · intro he; subst he; cases hex
    · intro he; subst he; cases huc

theorem validURLPathSegment_renderList_injective {s₁ s₂ : ValidURLPathSegment}
    (h : s₁.renderList = s₂.renderList) : s₁ = s₂ := by
  have h1 : s₁.toUnits.renderList = s₁.renderList := s₁.toUnits_renderList
  have h2 : s₂.toUnits.renderList = s₂.renderList := s₂.toUnits_renderList
  have hrender : s₁.render = s₂.render := by simp [ValidURLPathSegment.render, h]
  cases s₁ with
  | regular u1 hn1 hm1 =>
      cases s₂ with
      | regular u2 _ _ =>
          have hrl : u1.renderList = u2.renderList := h
          have hu := validURLUnits_renderList_injective hrl
          subst hu; rfl
      | singleDot s2 hd2 =>
          exfalso
          have heq : u1.render = s2 := string_ext_list (by
            have h' : renderURLUnitsList u1.units = s2.toList := h
            simpa [ValidURLUnits.render, renderURLUnits] using h')
          have hbad : isSingleDotSegment u1.render = true := by rw [heq]; exact hd2
          simp [hbad] at hn1
      | doubleDot s2 hd2 =>
          exfalso
          have heq : u1.render = s2 := string_ext_list (by
            have h' : renderURLUnitsList u1.units = s2.toList := h
            simpa [ValidURLUnits.render, renderURLUnits] using h')
          have hbad : isDoubleDotSegment u1.render = true := by rw [heq]; exact hd2
          simp [hbad] at hm1
  | singleDot s1 hd1 =>
      cases s₂ with
      | regular u2 hn2 _ =>
          exfalso
          have heq : s1 = u2.render := string_ext_list (by
            have h' : s1.toList = renderURLUnitsList u2.units := h
            simpa [ValidURLUnits.render, renderURLUnits] using h')
          have hbad : isSingleDotSegment u2.render = true := by rw [← heq]; exact hd1
          simp [hbad] at hn2
      | singleDot s2 _ =>
          have hs : s1 = s2 := string_ext_list h
          subst hs; rfl
      | doubleDot s2 hd2 =>
          exfalso
          have hs : s1 = s2 := string_ext_list h
          rw [← hs] at hd2
          have := singleDot_not_doubleDot hd1
          rw [this] at hd2; cases hd2
  | doubleDot s1 hd1 =>
      cases s₂ with
      | regular u2 _ hm2 =>
          exfalso
          have heq : s1 = u2.render := string_ext_list (by
            have h' : s1.toList = renderURLUnitsList u2.units := h
            simpa [ValidURLUnits.render, renderURLUnits] using h')
          have hbad : isDoubleDotSegment u2.render = true := by rw [← heq]; exact hd1
          simp [hbad] at hm2
      | singleDot s2 hd2 =>
          exfalso
          have hs : s1 = s2 := string_ext_list h
          rw [hs] at hd1
          have := singleDot_not_doubleDot hd2
          rw [this] at hd1; cases hd1
      | doubleDot s2 _ =>
          have hs : s1 = s2 := string_ext_list h
          subst hs; rfl

theorem validURLPathSegment_render_injective {s₁ s₂ : ValidURLPathSegment}
    (h : s₁.render = s₂.render) : s₁ = s₂ :=
  validURLPathSegment_renderList_injective (by simpa [ValidURLPathSegment.render] using congrArg String.toList h)

/-! ## URL Semantic Evaluators (§4.3 ↔ §4.4) -/

def evalPathSegmentBytes (seg : ValidURLPathSegment) : String :=
  utf8PercentEncodeList inPathEncodeSet seg.renderList

def applyPathSegment (url : URLRecord) (seg : ValidURLPathSegment) (isLast : Bool) : URLRecord :=
  match seg with
  | .doubleDot _ _ =>
      let u1 := url.shortenPath
      if isLast then { u1 with path := appendPathSegment u1.path "" } else u1
  | .singleDot _ _ =>
      if isLast then { url with path := appendPathSegment url.path "" } else url
  | .regular _ _ _ =>
      let encSeg := evalPathSegmentBytes seg
      if url.scheme == "file" && url.path == .list [] && isWindowsDriveLetter encSeg then
        { url with path := appendPathSegment url.path (normalizeWindowsDriveLetter encSeg) }
      else
        { url with path := appendPathSegment url.path encSeg }

def evalSegmentsAux (url : URLRecord) : List ValidURLPathSegment → URLRecord
  | [] => url
  | [seg] => applyPathSegment url seg true
  | seg :: rest => evalSegmentsAux (applyPathSegment url seg false) rest

def evalSchemeRelativeSpecial {toASCII : ToASCIIFn} (scheme : String)
    (sr : ValidSchemeRelativeSpecial toASCII) : URLRecord :=
  let u0 : URLRecord :=
    { scheme := scheme, host := some (evalHostGrammar sr.host), port := normalizePort scheme sr.port }
  match sr.path with
  | none => { u0 with path := .list [""] }
  | some pa => evalSegmentsAux u0 pa.segs

def evalSchemeRelative (scheme : String) (sr : ValidSchemeRelative) : URLRecord :=
  let (h, port) := match sr.hostPort with
    | .empty => (Host.empty, none)
    | .hostPort oh p? => (evalOpaqueHostGrammar oh, normalizePort scheme p?)
  let u0 : URLRecord := { scheme := scheme, host := some h, port := port }
  match sr.path with
  | none => u0
  | some pa => evalSegmentsAux u0 pa.segs

def evalSchemeRelativeFile {toASCII : ToASCIIFn} (sr : ValidSchemeRelativeFile toASCII) : URLRecord :=
  match sr.body with
  | .empty => { scheme := "file", host := some Host.empty, path := .list [""] }
  | .pathOnly pa => evalSegmentsAux { scheme := "file", host := some Host.empty } pa.segs
  | .hostPath h pa? =>
      let h' := match evalHostGrammar h with | Host.domain "localhost" => Host.empty | x => x
      let u0 : URLRecord := { scheme := "file", host := some h' }
      match pa? with
      | none => { u0 with path := .list [""] }
      | some pa => evalSegmentsAux u0 pa.segs

def evalPathAbsoluteNonAuth (base : Option URLRecord) (pa : ValidPathAbsoluteNonAuthority) : URLRecord :=
  match base with
  | some b =>
      if b.scheme == "file" then
        let uBase : URLRecord := { scheme := "file", host := b.host }
        let uInit :=
          if !(startsWithWindowsDriveLetterList (pa.renderList.drop 1)) then
            match b.path with
            | .list (p0 :: _) =>
                if isNormalizedWindowsDriveLetter p0 then { uBase with path := .list [p0] } else uBase
            | _ => uBase
          else uBase
        evalSegmentsAux uInit pa.path.segs
      else
        let uBase : URLRecord :=
          { scheme := b.scheme, username := b.username, password := b.password,
            host := b.host, port := b.port }
        evalSegmentsAux uBase pa.path.segs
  | none =>
      evalSegmentsAux { scheme := "", host := none } pa.path.segs

def evalPathRelative (b : URLRecord) (pr : ValidPathRelativeSchemeLess) (hasQuery : Bool) : URLRecord :=
  let baseRec : URLRecord :=
    if b.scheme == "file" then
      { scheme := "file", host := b.host, path := b.path, query := b.query }
    else
      { scheme := b.scheme, username := b.username, password := b.password,
        host := b.host, port := b.port, path := b.path, query := b.query }
  if pr.path.renderList.isEmpty then
    if hasQuery then { baseRec with query := none } else baseRec
  else
    evalSegmentsAux ({ baseRec with query := none }.shortenPath) pr.path.segs

def evalOpaquePath (scheme : String) (op : ValidOpaquePath) : URLRecord :=
  { scheme := scheme, host := none, path := .opaque (utf8PercentEncodeString inC0EncodeSet op.render) }

def attachQueryFragment (enc : QueryEncoder) (u : URLRecord)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) : URLRecord :=
  let u1 := match q? with
    | none => u
    | some q => { u with query := some (enc u.isSpecial q.render) }
  match f? with
  | none => u1
  | some f => { u1 with fragment := some (utf8PercentEncodeString inFragmentEncodeSet f.render) }

def evalAbsoluteBody {toASCII : ToASCIIFn} : ValidAbsoluteBody toASCII → URLRecord
  | .special sch _ sr => evalSchemeRelativeSpecial sch.lower sr
  | .nonSpecial sch _ (.schemeRelative sr) => evalSchemeRelative sch.lower sr
  | .nonSpecial sch _ (.pathAbsNonAuth pa) => evalSegmentsAux { scheme := sch.lower, host := none } pa.path.segs
  | .nonSpecial sch _ (.opaquePath op) => evalOpaquePath sch.lower op
  | .file _ _ sr => evalSchemeRelativeFile sr

def evalAbsoluteURL {toASCII : ToASCIIFn} (enc : QueryEncoder)
    (abs : ValidAbsoluteURL toASCII) (f? : Option ValidURLFragment) : URLRecord :=
  attachQueryFragment enc (evalAbsoluteBody abs.body) abs.query f?

def evalRelativeBody {toASCII : ToASCIIFn} (b : URLRecord) (hasQuery : Bool) :
    ValidRelativeBody toASCII b → URLRecord
  | .pathAbsNonAuth pa => evalPathAbsoluteNonAuth (some b) pa
  | .pathRelSchemeLess pr => evalPathRelative b pr hasQuery
  | .schemeRelativeSpecial _ _ sr => evalSchemeRelativeSpecial b.scheme sr
  | .schemeRelativeFile _ sr => evalSchemeRelativeFile sr
  | .schemeRelativeNonSpecial _ sr => evalSchemeRelative b.scheme sr

def evalRelativeURL {toASCII : ToASCIIFn} (enc : QueryEncoder) {b : URLRecord}
    (rel : ValidRelativeURL toASCII b) (f? : Option ValidURLFragment) : URLRecord :=
  attachQueryFragment enc (evalRelativeBody b rel.query.isSome rel.body) rel.query f?

def evalRelativeURLWithFragment {toASCII : ToASCIIFn} (enc : QueryEncoder) {b : URLRecord} :
    ValidRelativeURLWithFragment toASCII b → URLRecord
  | .opaqueBase _ frag =>
      attachQueryFragment enc { scheme := b.scheme, path := b.path, query := b.query } none (some frag)
  | .normalBase _ rel frag => evalRelativeURL enc rel frag

def evalURLGrammar {toASCII : ToASCIIFn} {base : Option URLRecord}
    (d : ValidURLDerivation toASCII base) (enc : QueryEncoder := utf8QueryEncoder) : URLRecord :=
  match d with
  | .absolute abs f? => evalAbsoluteURL enc abs f?
  | .relative _ rel => evalRelativeURLWithFragment enc rel

def qfRenderList (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) : List Char :=
  (match q? with | none => [] | some q => ['?'] ++ q.renderList) ++
  (match f? with | none => [] | some f => ['#'] ++ f.renderList)

theorem qfRenderList_head_props (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    qfRenderList q? f? = [] ∨
    (qfRenderList q? f?).head? = some '?' ∨
    (qfRenderList q? f?).head? = some '#' := by
  cases q? <;> cases f? <;> simp [qfRenderList]

end URL
