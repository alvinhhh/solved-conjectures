import CubeCover

namespace CubeLayer

open Finset

variable {n : ℕ} {C : Type} {R : LayerMarks n C}

/-- Flips outside the fixed coordinates connect every pair of vertices of a face. -/
theorem propagate {x y : Vertex n} (s : Finset (Fin n)) (he : ∀ j ∈ s, y j = x j)
    (P : Vertex n → Prop) (hx : P x)
    (step : ∀ z : Vertex n, (∀ j ∈ s, z j = x j) → P z → ∀ k ∉ s, P (flip z k)) :
    P y := by
  -- Induct on a set containing all possible disagreements with x.
  have reach (t : Finset (Fin n)) (z : Vertex n) (hs : ∀ j ∈ s, z j = x j)
      (ht : ∀ j ∉ t, z j = x j) : P z := by
    induction t using Finset.induction_on generalizing z with
    | empty =>
      have hz : z = x := funext fun j => ht j (notMem_empty j)
      exact hz.symm ▸ hx
    | @insert k t _ ih =>
      by_cases hk : z k = x k
      · apply ih z hs
        intro j hj
        by_cases e : j = k
        · exact e.symm ▸ hk
        exact ht j (by simp [e, hj])
      have hks : k ∉ s := fun h => hk (hs k h)
      have hf : ∀ j ∈ s, flip z k j = x j := by
        intro j hj
        exact (flip_other z (show j ≠ k from fun e => hks (e ▸ hj))).trans (hs j hj)
      have hp : P (flip z k) := by
        apply ih _ hf
        intro j hj
        by_cases e : j = k
        · subst j
          rw [flip_self]
          exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ hk
        exact (flip_other z e).trans (ht j (by simp [e, hj]))
      simpa only [flip_twice] using step _ hf hp k hks
  exact reach univ y he (by simp)

/-- If every free flip toggles marking, one parity class is marked on the layer. -/
theorem parity_on_layer {i : Fin n} {b : Bool}
    (h : ∀ x : Vertex n, x i = b → ∀ k, k ≠ i →
      (i ∈ marked R (flip x k) ↔ i ∉ marked R x)) :
    ∃ p : ℕ, p < 2 ∧ ∀ x : Vertex n, x i = b → (i ∈ marked R x ↔ parity x = p) := by
  let a : Vertex n := fun _ => b
  obtain ⟨p, hp, ha⟩ : ∃ p : ℕ, p < 2 ∧ (i ∈ marked R a ↔ parity a = p) := by
    by_cases hm : i ∈ marked R a
    · exact ⟨parity a, Nat.mod_lt _ (by decide : 0 < 2), iff_of_true hm rfl⟩
    · refine ⟨1 - parity a, by omega, iff_of_false hm ?_⟩
      unfold parity
      omega
  refine ⟨p, hp, ?_⟩
  intro x hx
  refine propagate (x := a) (y := x) {i} (by simpa [a] using hx)
    (fun z => i ∈ marked R z ↔ parity z = p) ha ?_
  intro z hz hz' k hk
  have hzi : z i = b := hz i (mem_singleton_self i)
  have hki : k ≠ i := by simpa using hk
  change (i ∈ marked R z ↔ parity z = p) at hz'
  rw [h z hzi k hki, hz']
  have hflip := parity_flip z k
  unfold parity at hflip ⊢
  omega

end CubeLayer
