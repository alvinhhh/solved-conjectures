import RegionDefs
import SketchLift

namespace SketchRegion
open SketchLimit

/-- A common simulation of each linear noise law suffices for paired optimality. -/
theorem best_of_sim {n k : ℕ} {a b : ℝ} (h : k ≤ n)
    (hs : ∀ A : Cube n →ₗ[Bit] Cube k, Sim k a b (out a A) (out b A)) :
    SketchLimit.Best h a b := by
  intro C D
  obtain ⟨K, hK, htotal, ha, hb⟩ := hs C.map
  refine SketchLimit.lift_kernel h C D K hK htotal fun r hr f => ?_
  have hsim : ∀ y, ∑ x, mass r x * K x y = out r C.map y := by
    rcases show r = a ∨ r = b from hr with rfl | rfl
    · exact ha
    · exact hb
  calc
    _ = ∑ y, out r C.map y * f y := by
      simp only [out, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul]
    _ = _ := by
      simp only [← hsim, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]

end SketchRegion
