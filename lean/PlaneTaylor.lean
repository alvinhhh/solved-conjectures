import PlaneSlice
import Mathlib.Algebra.Order.Ring.Abs

/-! Uniform polynomial approximation of a tilted subset statistic. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u}

/-- The degree-nine Taylor polynomial at zero. -/
def expPoly (x : ℝ) := ∑ j ∈ range 10, x^j / j.factorial

private theorem expPoly_lip (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |expPoly x - expPoly y| ≤ 45 * |x - y| := by
  have hb : max |x| |y| ≤ 1 := max_le hx hy
  unfold expPoly
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range 10, |x-y| * (j:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      have hj : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (j.factorial:ℝ))]
      refine le_trans (div_le_self (abs_nonneg _) hj) ((abs_pow_sub_pow_le x y j).trans ?_)
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hb)
    _ = 45 * |x-y| := by
      rw [← mul_sum, mul_comm]
      congr 1
      norm_num [sum_range_succ]

private theorem point_error (x y B : ℝ) (hx : |x| ≤ B) (hB : B ≤ 1) (hy : |y| ≤ 1) :
    |Real.exp x - expPoly y| ≤ 2 * B^10 + 45 * |x-y| := by
  refine (abs_sub_le _ (expPoly x) _).trans (add_le_add ?_ (expPoly_lip x y (hx.trans hB) hy))
  have ht := Real.exp_bound (hx.trans hB) (n := 10) (by norm_num)
  refine ht.trans ?_
  rw [mul_comm 2]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx 10)
    (by norm_num [Nat.factorial]) (by positivity) (by positivity)

section
variable [DecidableEq α]

private theorem low_power (U : Finset α → ℝ) (hU : Low 10 U) (j : ℕ) :
    Low (10*j) (U^j) := by
  induction j with
  | zero =>
    rw [pow_zero, mul_zero]
    exact Low.const _ 1
  | succ j ih =>
    rw [pow_succ, Nat.mul_succ]
    exact low_mul _ _ _ _ ih hU

theorem low_expPoly (U : Finset α → ℝ) (a : ℝ) (hU : Low 10 U) :
    Low 90 (fun E => expPoly (a * U E)) := by
  have hid : (fun E => expPoly (a * U E)) =
      ∑ j ∈ range 10, ((j.factorial : ℝ)⁻¹) • ((a • U)^j) := by
    funext E
    simp only [expPoly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, div_eq_inv_mul]
  rw [hid]
  refine Low.finset_sum _ _ fun j hj => Low.scale _ ?_
  have hj' := mem_range.mp hj
  exact (low_power _ (Low.scale a hU) j).mono (by omega)

end

variable [Fintype α]

theorem avg_constant (k : ℕ) (hk : k ≤ Fintype.card α) (c : ℝ) :
    avg k (fun _ : Finset α => c) = c := by
  have hn : 0 < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [avg, sum_const, nsmul_eq_mul, full, card_powersetCard, card_univ,
    mul_div_cancel_left₀ _ hn.ne']

theorem avg_abs_mono {k : ℕ} {f g : Finset α → ℝ}
    (h : ∀ E ∈ full α k, |f E| ≤ g E) : |avg k f| ≤ avg k g := by
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ ((Fintype.card α).choose k : ℝ))]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h)) (by positivity)

theorem avg_abs_bound (k : ℕ) (hk : k ≤ Fintype.card α) (f : Finset α → ℝ)
    (b : ℝ) (h : ∀ E ∈ full α k, |f E| ≤ b) : |avg k f| ≤ b :=
  (avg_abs_mono (g := fun _ => b) h).trans_eq (avg_constant k hk b)

theorem avg_taylor (k : ℕ) (hk : k ≤ Fintype.card α)
    (Y U : Finset α → ℝ) (a B e : ℝ) (ha : 0 ≤ a) (hB : B ≤ 1)
    (hY : ∀ E ∈ full α k, |a * Y E| ≤ B)
    (hU : ∀ E ∈ full α k, |a * U E| ≤ 1)
    (herr : avg k (fun E => |Y E - U E|) ≤ e) :
    |avg k (fun E => Real.exp (a * Y E)) - avg k (fun E => expPoly (a * U E))| ≤
      2*B^10 + 45*a*e := by
  let d := fun E => |Y E - U E|
  let c := fun _ : Finset α => 2*B^10
  rw [← slice_avg_sub]
  refine (avg_abs_mono (g := c + (45*a) • d) ?_).trans ?_
  · intro E hE
    have hr := point_error _ _ B (hY E hE) hB (hU E hE)
    rw [← mul_sub, abs_mul, abs_of_nonneg ha, ← mul_assoc] at hr
    exact hr
  · rw [slice_avg_add, slice_avg_smul, avg_constant k hk]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (by positivity))

end
end SteinerTime

#print axioms SteinerTime.low_expPoly
#print axioms SteinerTime.avg_constant
#print axioms SteinerTime.avg_abs_mono
#print axioms SteinerTime.avg_abs_bound
#print axioms SteinerTime.avg_taylor
