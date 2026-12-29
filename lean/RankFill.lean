import RankPrefix
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace RankElection

theorem fill_ballot {V X : Type} [Fintype V] [Fintype X] {d : ℕ} (v : V)
    (p : X → ℕ) (h : ∀ a b, p a < d → p a = p b → a = b) :
    ∃ e : (X ⊕ (V × Fin d)) ≃ Fin (Fintype.card (X ⊕ (V × Fin d))),
      (∀ r : ℕ, r ≤ d → ∀ x : X, (e (.inl x)).val < r ↔ p x < r) ∧
      (∀ u : V, ∀ i : Fin d, (e (.inr (u,i))).val < d → u = v) := by
  classical
  let f : Fin d → X ⊕ (V × Fin d) := fun i =>
    if hi : ∃ x, p x = i.val then .inl (Classical.choose hi) else .inr (v, i)
  have core (i : Fin d) (x : X) : f i = .inl x ↔ p x = i.val := by
    unfold f
    by_cases hi : ∃ y, p y = i.val
    · rw [dite_eq_left hi]
      have hx : p (Classical.choose hi) = i.val := Classical.choose_spec hi
      constructor
      · intro he
        rw [← Sum.inl.inj he]
        exact hx
      · intro he
        have hlt : p (Classical.choose hi) < d := by
          rw [hx]
          exact i.isLt
        exact congrArg Sum.inl (h (Classical.choose hi) x hlt (hx.trans he.symm))
    · rw [dite_eq_right hi]
      constructor
      · intro he
        cases he
      · intro he
        exact (hi ⟨x, he⟩).elim
  have pad (i : Fin d) (u : V) (j : Fin d) : f i = .inr (u, j) → u = v ∧ j = i := by
    intro he
    unfold f at he
    split at he
    · cases he
    · cases he
      exact ⟨rfl, rfl⟩
  have hf : Function.Injective f := by
    intro i j hij
    cases hi : f i with
    | inl x =>
      have hj := hij.symm.trans hi
      exact Fin.ext (((core i x).mp hi).symm.trans ((core j x).mp hj))
    | inr z =>
      obtain ⟨u, k⟩ := z
      have hj := hij.symm.trans hi
      exact (pad i u k hi).2.symm.trans (pad j u k hj).2
  obtain ⟨e, _, hprefix⟩ := extend_prefix f hf
  refine ⟨e, ?_, ?_⟩
  · intro r hr x
    rw [hprefix r hr (.inl x)]
    constructor
    · rintro ⟨i, hi, he⟩
      rw [(core i x).mp he]
      exact hi
    · intro hx
      let i : Fin d := ⟨p x, Nat.lt_of_lt_of_le hx hr⟩
      exact ⟨i, hx, (core i x).mpr rfl⟩
  · intro u i hi
    obtain ⟨j, _, he⟩ := (hprefix d (Nat.le_refl d) (.inr (u, i))).mp hi
    exact (pad j u i he).1

end RankElection
