import DyadicModel
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace DyadicMeans

theorem moments (c : ℝ) :
    HasSum (fun i : ℕ => w i * ((i : ℝ) - c)^2) (2 * ((c - 1)^2 + 2)) := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h₀ : HasSum (fun i : ℕ => w i) 2 := by
    simpa only [w] using hasSum_geometric_two
  have h₁ : HasSum (fun i : ℕ => (i : ℝ) * w i) 2 := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hr) using 1 <;> norm_num [w]
  have h₂ : HasSum (fun i : ℕ => (i : ℝ)^2 * w i) 6 := by
    convert (hasSum_sq_mul_geometric_of_norm_lt_one hr) using 1 <;> norm_num [w]
  convert (h₂.sub (h₁.mul_left (2 * c))).add (h₀.mul_left (c^2)) using 1
  · funext i
    ring
  · ring

theorem sums {k m : ℕ} {p : ℕ → ℝ} (ht : Tail k p) (hp : ∀ i, 0 < p i)
    (a : Code m) : Summable (fun i => p i * nearest a i) := by
  have hw : Summable (fun i : ℕ => w (i + 1) * (x i - a 0)^2) := by
    refine ((moments (a 0 - 1)).summable.mul_left (1 / 2 : ℝ)).congr ?_
    intro i
    rw [w_succ]
    unfold x
    ring
  have hb : Summable (fun i : ℕ => p i * (x i - a 0)^2) := by
    apply hw.congr_atTop
    refine Filter.eventually_atTop.2 ⟨k, ?_⟩
    intro i hi
    exact congrArg (fun z : ℝ => z * (x i - a 0)^2) (ht i (hi.trans (Nat.le_succ i))).symm
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (le_of_lt (hp i)) (nearest_nonneg a i))
    (fun i => mul_le_mul_of_nonneg_left (nearest_le a i 0) (le_of_lt (hp i))) hb

#print axioms moments
#print axioms sums

end DyadicMeans
