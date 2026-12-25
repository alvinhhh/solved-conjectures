import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BranchOrder

open Set Filter Real
open scoped Topology

/-- The tangent at t to x ↦ x^p on the positive half-line. -/
def supportLine (p t x : ℝ) := t^(p-1) * (p*x - (p-1)*t)

/-- The power up to N and its supporting line thereafter, zero on negatives. -/
def test (p N x : ℝ) := supportLine p (min (max 0 x) N) x

theorem tangent_at {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    supportLine p x x = x ^ p := by
  rw [supportLine, show p*x - (p-1)*x = x by ring]
  rcases hx.eq_or_lt with rfl | hx
  · rw [mul_zero, zero_rpow (by linarith : p ≠ 0)]
  rw [rpow_sub hx, rpow_one, div_mul_cancel₀ _ hx.ne']

theorem tangent_under {p t x : ℝ} (hp : 1 < p) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    supportLine p t x ≤ x ^ p := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [supportLine,zero_rpow (sub_pos.mpr hp).ne',zero_mul]
    exact rpow_nonneg hx _
  have q := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x/t - 1 by linarith [div_nonneg hx ht.le]) hp.le
  rw [show (1:ℝ) + (x/t - 1) = x/t by ring, div_rpow hx ht.le,le_div_iff₀ (rpow_pos_of_pos ht p)] at q
  rw [supportLine, rpow_sub ht, rpow_one]
  apply le_trans _ q
  apply le_of_eq
  field_simp
  ring

private theorem clamp_mem {N : ℝ} (hN : 0 ≤ N) (x : ℝ) :
    min (max 0 x) N ∈ Icc (0 : ℝ) N := ⟨le_min (le_max_left _ _) hN,min_le_right _ _⟩

theorem test_agrees {p N x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hN : x ≤ N) :
    test p N x = x^p := by
  rw [test, max_eq_right hx, min_eq_left hN,tangent_at hp hx]

theorem support_test {p N t : ℝ} (hp : 1 < p) (ht : t ∈ Icc 0 N) (x : ℝ) :
    supportLine p t x ≤ test p N x := by
  have hN : 0 ≤ N := ht.1.trans ht.2
  have hp' := sub_pos.mpr hp
  have pp : 0 ≤ p := by linarith
  by_cases hx : x ≤ 0
  · rw [test,max_eq_left hx,min_eq_left hN]
    change supportLine p t x ≤ (0:ℝ)^(p-1) * (p*x - (p-1)*0)
    rw [zero_rpow hp'.ne',zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg ht.1 _)
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos pp hx).trans
        (mul_nonneg hp'.le ht.1)))
  by_cases h : x ≤ N
  · rw [test_agrees hp (le_of_not_ge hx) h]
    exact tangent_under hp ht.1 (le_of_not_ge hx)
  have htN := (tangent_under hp ht.1 hN).trans_eq (tangent_at hp hN).symm
  have hm := mul_le_mul_of_nonneg_right (rpow_le_rpow ht.1 ht.2 hp'.le)
    (mul_nonneg pp (sub_nonneg.mpr (le_of_not_ge h)))
  rw [test,max_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge h)]
  unfold supportLine at htN ⊢
  linear_combination htN + hm

theorem test_convex {p N : ℝ} (hp : 1 < p) (hN : 0 ≤ N) :
    ConvexOn ℝ univ (test p N) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let t := min (max 0 (a*x+b*y)) N
  have ht : t ∈ Icc 0 N := clamp_mem hN _
  have a1 := mul_le_mul_of_nonneg_left (support_test hp ht x) ha
  have b1 := mul_le_mul_of_nonneg_left (support_test hp ht y) hb
  change supportLine p t (a*x+b*y) ≤ _
  apply le_trans _ (add_le_add a1 b1)
  apply le_of_eq
  unfold supportLine
  linear_combination t^(p-1) * (p-1)*t * hab

theorem test_cont {p : ℝ} (hp : 1 < p) (N : ℝ) : Continuous (test p N) := by
  have h : 0 ≤ p-1 := sub_nonneg.mpr hp.le
  have he : Continuous (fun x : ℝ => min (max 0 x) N) :=
    (continuous_const.max continuous_id').min continuous_const
  exact ((continuous_rpow_const h).comp he).mul
    ((continuous_const.mul continuous_id').sub (continuous_const.mul he))

theorem test_bound {p N : ℝ} (hp : 1 < p) (hN : 0 ≤ N) (x : ℝ) :
    0 ≤ test p N x ∧ test p N x ≤ N^(p-1) * (p * |x|) := by
  have ht := clamp_mem hN x
  constructor
  · have e := support_test hp (show (0 : ℝ) ∈ Icc (0 : ℝ) N from ⟨le_rfl,hN⟩) x
    rwa [supportLine,zero_rpow (sub_pos.mpr hp).ne',zero_mul] at e
  have pp : 0 ≤ p := by linarith
  have pm := (sub_pos.mpr hp).le
  unfold test supportLine
  have hle := (sub_le_self (p*x) (mul_nonneg pm ht.1)).trans
    (mul_le_mul_of_nonneg_left (le_abs_self x) pp)
  exact (mul_le_mul_of_nonneg_left hle (rpow_nonneg ht.1 _)).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow ht.1 ht.2 pm) (mul_nonneg pp (abs_nonneg x)))

end BranchOrder

#print axioms BranchOrder.supportLine
#print axioms BranchOrder.test
#print axioms BranchOrder.tangent_at
#print axioms BranchOrder.tangent_under
#print axioms BranchOrder.test_agrees
#print axioms BranchOrder.support_test
#print axioms BranchOrder.test_convex
#print axioms BranchOrder.test_cont
#print axioms BranchOrder.test_bound
