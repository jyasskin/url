import URL.Spec.Setters
import URL.Proofs.Invariants

/-!
# Setter Invariant & Equivalence Proofs (`URL/Proofs/Setters.lean`)

Proves `URLInvariant` preservation for `setUsername`, `setPassword`, `setHrefAttr`,
`setUsernameAttr`, `setPasswordAttr`, and the clearing branches of `setPortAttr`, `setSearchAttr`,
and `setHashAttr`, plus consistency with `applyURLSetter`.
-/

namespace URL

theorem setUsername_preserves_invariants {u : URLRecord} (hu : URLInvariant u)
    (username : String) : URLInvariant (setUsername u username) :=
  { hu with
    username_ascii := utf8PercentEncode_isAscii (fun _ hb => inUserinfoEncodeSet_gt_7E hb) username }

theorem setPassword_preserves_invariants {u : URLRecord} (hu : URLInvariant u)
    (password : String) : URLInvariant (setPassword u password) :=
  { hu with
    password_ascii := utf8PercentEncode_isAscii (fun _ hb => inUserinfoEncodeSet_gt_7E hb) password }

theorem setUsernameAttr_preserves_invariants {u0 : URLRecord} (hu : URLInvariant u0)
    (newValue : String) : URLInvariant (setUsernameAttr u0 newValue) := by
  unfold setUsernameAttr
  split
  · exact hu
  · exact setUsername_preserves_invariants hu newValue

theorem setPasswordAttr_preserves_invariants {u0 : URLRecord} (hu : URLInvariant u0)
    (newValue : String) : URLInvariant (setPasswordAttr u0 newValue) := by
  unfold setPasswordAttr
  split
  · exact hu
  · exact setPassword_preserves_invariants hu newValue

theorem setHrefAttr_preserves_invariants (u : UTS46) (q : QueryEncoder) (newValue : String)
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true)
    {res : URLRecord} {errs : List ValidationError}
    (h : setHrefAttr u q newValue = .ok (res, errs)) : URLInvariant res := by
  unfold setHrefAttr at h
  cases hparse : basicURLParserFull u q true newValue none none none with
  | mk r pair =>
    rcases pair with ⟨e, failed⟩
    rw [hparse] at h
    cases failed with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact basicURLParserFull_preserves_invariants u q true newValue none
        (fun _ hm => by simp at hm) hToASCIIAscii hparse

theorem setPortAttr_empty_preserves_invariants {u0 : URLRecord} (hu : URLInvariant u0) :
    URLInvariant (setPortAttr (u := u) (q := q) u0 "").1 := by
  unfold setPortAttr
  split
  · exact hu
  · simp only [beq_self_eq_true, ↓reduceIte]
    exact { hu with port_valid := fun _ hm => by simp at hm }

theorem setSearchAttr_empty_preserves_invariants {u0 : URLRecord} (hu : URLInvariant u0) :
    URLInvariant (setSearchAttr (u := u) (q := q) u0 "").1 := by
  unfold setSearchAttr
  simp only [beq_self_eq_true, ↓reduceIte]
  exact { hu with query_ascii := fun _ hm => by simp at hm }

theorem setHashAttr_empty_preserves_invariants {u0 : URLRecord} (hu : URLInvariant u0) :
    URLInvariant (setHashAttr (u := u) (q := q) u0 "").1 := by
  unfold setHashAttr
  simp only [beq_self_eq_true, ↓reduceIte]
  exact { hu with fragment_ascii := fun _ hm => by simp at hm }

theorem setHrefAttr_eq_basicURLParser (u : UTS46) (q : QueryEncoder) (newValue : String) :
    setHrefAttr u q newValue = basicURLParser_patched u q newValue none := by
  unfold setHrefAttr
  have hno := basicURLParserFull_no_override u q true newValue none
  cases hfull : basicURLParserFull u q true newValue none none none with
  | mk res pair =>
    rcases pair with ⟨errs, failed⟩
    rw [hfull] at hno
    cases failed <;> simpa [basicURLParser_patched] using hno

end URL
