namespace URL.Spec

/-! ## Generic Termination & List Helpers for Generated Spec Modules -/

theorem getElem?_some_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  rw [List.getElem?_eq_some_iff] at h
  exact h.1

theorem getElem?_none_ge {α : Type} {xs : List α} {i : Nat}
    (h : xs[i]? = none) : xs.length ≤ i := by
  rw [List.getElem?_eq_none_iff] at h
  exact h

theorem ite_eq_elim {c : Prop} [Decidable c] {α : Type} {t e rhs : α} {P : Prop}
    (h : (if c then t else e) = rhs)
    (ht : c → t = rhs → P) (he : ¬ c → e = rhs → P) : P := by
  split at h
  · exact ht ‹_› h
  · exact he ‹_› h

end URL.Spec

syntax "split_with_ite_at " ident tactic : tactic
macro_rules
  | `(tactic| split_with_ite_at $h:ident $leaf:tactic) =>
    `(tactic| (
      try dsimp (config := { zeta := true, zetaDelta := false, beta := false, eta := false, iota := false, proj := false }) only at $h:ident
      first
        | ($leaf; done)
        | (refine URL.Spec.ite_eq_elim $h:ident (fun _ $h:ident => ?_) (fun _ $h:ident => ?_) <;> split_with_ite_at $h $leaf)
        | (split at $h:ident <;> split_with_ite_at $h $leaf)))

