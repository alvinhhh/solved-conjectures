import SingletonSigns

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

variable {α : Type} [Fintype α] {k : ℕ}

/-- A reference column and k+1 data columns. -/
def Design (C : α → Option (Fin (k+1)) → ℝ) (q : ℝ) : Prop :=
  (∀ i j, C i j = 0 ∨ C i j = 1) ∧
  ∀ u v, (∑ i, C i u * C i v) = q + (if u = v then q else 0)

theorem incidence [DecidableEq α] {H : α → α → ℝ} {e : α}
    (h : Table H e) (hc : Fintype.card α = k + 3) :
    ∃ C : α → Option (Fin (k+1)) → ℝ, Design C ((k + 3 : ℝ) / 4) := by
  let p₀ : Option (Option (Fin (k+1))) ≃ α :=
    Fintype.equivOfCardEq (by simp [hc])
  let p := p₀.trans (Equiv.swap (p₀ none) e)
  have hp : p none = e := by simp [p]
  let g (j : Option (Fin (k+1))) := p (some j)
  have hg (u v) : g u = g v ↔ u = v := by simp [g]
  have hn (j) : g j ≠ e := by rw [← hp]; simp [g]
  obtain ⟨hw, hb, ho⟩ := h
  have hs (j) : (∑ i, H i (g j)) = 0 := by
    simpa [hw, hn] using ho (g j) e
  refine ⟨fun i j => (1 - H i (g j)) / 2, ?_, ?_⟩
  · intro i j
    rcases hb i (g j) with h | h <;> norm_num [h]
  · intro u v
    calc
      _ = (∑ i, (1 - H i (g u) - H i (g v) + H i (g u) * H i (g v))) / 4 := by
        rw [div_eq_mul_inv _ (4 : ℝ), Finset.sum_mul]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hs, hs, ho]
        simp only [hg, sum_const, card_univ, nsmul_eq_mul, hc, Nat.cast_add, Nat.cast_ofNat]
        split <;> ring

#print axioms Design
#print axioms incidence
end SingletonRatio
