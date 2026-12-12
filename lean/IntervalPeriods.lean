import IntervalGame

/- Public theorem signatures, with only Periods definitions in the target.
The hypothesis on the move set allows every finite representation of the interval. -/
open Periods
theorem interval_result {V : Type} [DecidableEq V] {E : V → V → Prop}
    {D : Finset ℕ} {N : ℕ} (hN : 0 < N) (hD : ∀ d, d ∈ D ↔ 1 ≤ d ∧ d ≤ N)
    (hE : Simple E) {B : Finset V} {r : V} (hr : r ∈ B) (hc : Connected E B)
    {A : ℕ → Finset V} (ha : ∀ k, Attaches E B r k (A k)) :
    Least (fun k => grundy E D (A k)) (N+1) ∧
    ∀ k ≥ (if B.card ≤ 2 then 0 else N + (B.card-2)*((N+1)*N)),
      grundy E D (A (k+(N+1))) = grundy E D (A k) := by
  have eq : D = IntervalGame.sizes N := by
    ext d
    exact (hD d).trans IntervalGame.mem_sizes.symm
  rw [eq]
  exact ⟨IntervalGame.attached_least hN hE hr hc ha,
    IntervalGame.attached_period hE hr hc ha⟩

#print axioms interval_result
