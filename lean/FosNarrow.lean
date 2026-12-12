import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A deterministic quadratic error bound for a narrow range of positive weights. -/

namespace Fos

noncomputable def eps : ℝ := 1/1024
noncomputable def raw (z : ℝ) : ℝ := 1 + eps * z
noncomputable def mix (z : ℝ) : ℝ := (raw z + raw (1/2)) / 2

private theorem eps_pos : 0 < eps := by unfold eps; positivity

private theorem raw_lower {z : ℝ} (hz : 0 ≤ z) : 1 ≤ raw z :=
  le_add_of_nonneg_right (mul_nonneg eps_pos.le hz)

private theorem raw_diff (z : ℝ) :
    |raw z - raw (1/2)| = eps * |z-1/2| := by
  rw [show raw z - raw (1/2) = eps * (z-1/2) by unfold raw; ring,
    abs_mul, abs_of_pos eps_pos]

private theorem expansion (n x A m : ℝ) (hn : 0 < n) (hA : 0 < A) (hm : 0 < m) :
    n^2 * (x/(n*A) + (x/(n*A))^2 - x/(n*A)/n - x/(n*m)) =
      n * ((m-A) * (x/(A*m))) + (x-A) * (x/(A*A)) := by
  field_simp
  ring

private theorem quadratic_error (x A B μ d D : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hμ : 1 ≤ μ)
    (hx : |x-A| ≤ D) (hb : |μ-B| ≤ D) (hd : |d| ≤ D) :
    d * (x/(A*B)) ≤ d/μ + 2 * D^2 := by
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hμp : 0 < μ := zero_lt_one.trans_le hμ
  have h₁ : |(x-A)/(A*B)| ≤ D := by
    rw [abs_div, abs_of_pos (mul_pos hAp hBp)]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hA hB)).trans hx
  have h₂ : |(μ-B)/(B*μ)| ≤ D := by
    rw [abs_div, abs_of_pos (mul_pos hBp hμp)]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hB hμ)).trans hb
  have hdiff : |x/(A*B)-1/μ| ≤ D+D := by
    rw [show x/(A*B)-1/μ = (x-A)/(A*B) + (μ-B)/(B*μ) by field_simp; ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have he : d * (x/(A*B)-1/μ) ≤ D*(D+D) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hd hdiff (abs_nonneg _) ((abs_nonneg d).trans hd)
  rw [mul_sub, ← mul_div_assoc d (1:ℝ) μ, mul_one] at he
  linarith only [he]

theorem narrow (n z y : ℝ) (hn : 1 ≤ n)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    let x := raw z
    let A := raw y
    let m := mix z
    let w := x / (n*A)
    n^2 * (w + w^2 - w / n - x/(n*m)) ≤
      (n*(m-A) + (x-A)) / raw (1/2) +
        6*(n+1)*eps^2*((z-1/2)^2+(y-1/2)^2) := by
  let μ := raw (1/2)
  let D := eps * (|z-1/2| + |y-1/2|)
  have hμ : 1 ≤ μ := raw_lower (by norm_num)
  have hA : 1 ≤ raw y := raw_lower hy.1
  have hm : 1 ≤ mix z := by
    change 1 ≤ (raw z + μ)/2
    linarith only [raw_lower hz.1, hμ]
  have hD : D = |raw z - μ| + |raw y - μ| := by
    unfold D μ
    rw [raw_diff, raw_diff, mul_add]
  have hmix : |mix z - μ| ≤ |raw z - μ| := by
    rw [show mix z - μ = (raw z - μ)/2 by unfold mix μ; ring, abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_self (abs_nonneg _) (by norm_num)
  have hx : |raw z - raw y| ≤ D := by
    rw [hD, abs_sub_comm (raw y) μ]
    exact abs_sub_le _ _ _
  have hd : |mix z - raw y| ≤ D := by
    rw [hD, abs_sub_comm (raw y) μ]
    exact (abs_sub_le _ μ _).trans (add_le_add hmix le_rfl)
  have hb : |μ - mix z| ≤ D := by
    rw [abs_sub_comm, hD]
    exact hmix.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hc : |μ - raw y| ≤ D := by
    rw [abs_sub_comm, hD]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have he : 2 * D^2 ≤ 6 * eps^2 * ((z-1/2)^2 + (y-1/2)^2) := by
    have hs : (|z-1/2| + |y-1/2|)^2 ≤ 3 * ((z-1/2)^2 + (y-1/2)^2) := by
      linarith only [sq_nonneg (|z-1/2| - |y-1/2|), sq_abs (z-1/2), sq_abs (y-1/2),
        sq_nonneg (z-1/2), sq_nonneg (y-1/2)]
    unfold D
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg eps)]
  have hn' := zero_lt_one.trans_le hn
  have h₁ := quadratic_error _ _ _ _ _ D hA hm hμ hx hb hd
  have h₂ := quadratic_error _ _ _ _ _ D hA hA hμ hx hc hx
  dsimp only
  rw [expansion _ _ _ _ hn' (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hm)]
  change _ ≤ (n*(mix z - raw y) + (raw z - raw y)) / μ + _
  rw [add_div, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h₁ hn'.le, h₂,
    mul_le_mul_of_nonneg_left he (by linarith only [hn] : 0 ≤ n+1)]

end Fos

#print axioms Fos.narrow
