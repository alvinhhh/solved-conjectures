import IVDefs
import PivotOrders
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring

/-! The permutation and swing-count definitions of the two indices. -/
noncomputable section
namespace Inverse
open Finset SSI

variable {α : Type} [DecidableEq α] [Fintype α]

def swings (v : Game α) (i : α) : ℕ :=
  ((univ.erase i).powerset.filter fun S => v S = 0 ∧ v (insert i S) = 1).card

def banzhaf (v : Game α) (i : α) : ℝ :=
  (swings v i : ℝ) / ∑ j, (swings v j : ℝ)

def shapley (v : Game α) (i : α) : ℝ :=
  (GLT.orderMean i (fun S => if v S = 0 ∧ v (insert i S) = 1 then 1 else 0) : ℝ)

private theorem swing_indicator {v : Game α} (hv : Simple v) (i : α) (S : Finset α) :
    (if v S = 0 ∧ v (insert i S) = 1 then (1:ℝ) else 0) = v (insert i S) - v S := by
  have hm := hv.1 (subset_insert i S)
  rcases hv.2.1 S with a|a <;> rcases hv.2.1 (insert i S) with b|b <;>
    simp [a, b] at hm ⊢
  exact (not_le.mpr zero_lt_one) hm

theorem shapley_eq {v : Game α} (hv : Simple v) : shapley v = phi v := by
  funext i
  rw [shapley, GLT.order_mean, Rat.cast_sum, phi]
  refine sum_congr rfl fun S _ => ?_
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, apply_ite Rat.cast,
    Rat.cast_one, Rat.cast_zero, swing_indicator hv i S, coeff]
  ring

theorem raw_eq {v : Game α} (hv : Simple v) (i : α) :
    raw v i = (1/2:ℝ) ^ (Fintype.card α - 1) * swings v i := by
  change avg (fun _ => (1/2:ℝ)) (diff i v) = _
  rw [avg_diff, swings]
  have hm (S : Finset α) : mass (univ.erase i) (fun _ => (1/2:ℝ)) S =
      (1/2:ℝ) ^ (Fintype.card α - 1) := by
    simp only [mass, show (1:ℝ) - 1/2 = 1/2 by norm_num, ite_self, prod_const,
      card_erase_of_mem (mem_univ i), card_univ]
  simp_rw [hm, ← swing_indicator hv i]
  rw [← mul_sum, ← sum_filter]
  simp

theorem banzhaf_eq {v : Game α} (hv : Simple v) : banzhaf v = bz v := by
  funext i
  simp only [banzhaf, bz, raw_eq hv, ← mul_sum]
  exact (mul_div_mul_left _ _ (by positivity : (1/2:ℝ) ^ (Fintype.card α - 1) ≠ 0)).symm

end Inverse

#print axioms Inverse.shapley_eq
#print axioms Inverse.raw_eq
#print axioms Inverse.banzhaf_eq
#print axioms Inverse.swings
#print axioms Inverse.banzhaf
#print axioms Inverse.shapley
