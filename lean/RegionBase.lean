import RegionDefs

open SketchLimit
namespace SketchRegion

variable {V : Type} [Fintype V] [AddCommGroup V] [Module Bit V] {n k : ℕ} {a b : ℝ}

/-- When all input coordinates fit, apply the sketch to the first `n` bits. -/
theorem sim_small (A : Cube n →ₗ[Bit] V) (hn : n ≤ k) :
    Sim k a b (out a A) (out b A) := by
  classical
  let K := fun (x : Cube k) (y : V) => if A ((truncation hn).map x) = y then (1 : ℝ) else 0
  have marginal (p : ℝ) (y : V) : ∑ x, mass p x * K x y = out p A y := by
    unfold K
    rw [truncation_marginal hn p (fun z => if A z = y then (1 : ℝ) else 0)]
    simp only [out, mul_ite, mul_one, mul_zero]
  refine ⟨K, ?_, ?_, marginal a, marginal b⟩
  · intro x y
    unfold K
    split <;> simp
  · intro x
    simp [K]

/-- A singleton codomain is simulated by the constant channel. -/
theorem sim_trivial (A : Cube n →ₗ[Bit] V) (hv : Fintype.card V ≤ 1) :
    Sim k a b (out a A) (out b A) := by
  have hcard : Fintype.card V = 1 := Nat.le_antisymm hv Fintype.card_pos
  have marginal (p : ℝ) (y : V) : ∑ x : Cube k, mass p x * 1 = out p A y := by
    have hA (z : Cube n) : A z = y := Fintype.card_le_one_iff.mp hv _ _
    simp only [out, hA, ite_true, mul_one, mass_total]
  refine ⟨fun _ _ => 1, fun _ _ => zero_le_one, ?_, marginal a, marginal b⟩
  intro x
  simp [hcard]

end SketchRegion
