import PlaneKernel
import PlaneSlice

namespace SteinerTime
open Finset

noncomputable def tilt (n : ℕ) (t : ℝ) (c : ℕ → ℝ) :=
  ∑ h ∈ range (90+1), c h * (-1:ℝ)^h * kernel n h t

private theorem abs_tilt_le (n : ℕ) (t : ℝ) (c : ℕ → ℝ) (ht : 0 ≤ t) :
    |tilt n t c| ≤ ∑ h ∈ range (90+1), |c h| * kernel n h t := by
  unfold tilt
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (kernel_bounds n h t ht).1, le_refl]

theorem tilt_early : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t r : ℝ) (c : ℕ → ℝ),
    0 ≤ t → 0 < r → 5 * Real.log r ≤ (n:ℝ) * Real.exp (-t) →
    (∀ h, h ≤ 90 → |c h| ≤ 2^90 * 4) → |tilt n t c| ≤ C / r^4 := by
  refine ⟨∑ h ∈ range (90+1), (2^90 * 4 : ℝ) *
    (5^h * (h.factorial : ℝ) * Real.exp h), ?_, ?_⟩
  · refine sum_pos (fun h _ => ?_) ⟨0, mem_range.mpr (by decide)⟩
    have : 0 < h.factorial := Nat.factorial_pos h
    positivity
  intro n t r c ht hr hl hc
  rw [sum_div]
  refine (abs_tilt_le n t c ht).trans (sum_le_sum fun h hh => ?_)
  rw [mul_div_assoc]
  exact mul_le_mul (hc h (Nat.le_of_lt_succ (mem_range.mp hh)))
    (kernel_early n h t r ht hr hl) (kernel_bounds n h t ht).1 (by positivity)

theorem tilt_gap (n : ℕ) (t a E : ℝ) (c d : ℕ → ℝ) (ht : 0 ≤ t) (hE : 0 ≤ E)
    (hb : ∀ k : ℕ, k ≤ 90 →
      |binEval 90 c k - binEval 90 d k - a * (k.choose 3 : ℝ)| ≤ E) :
    |tilt n t d - tilt n t c - a * kernel n 3 t| ≤ 91 * 2^90 * E := by
  let q : ℕ → ℝ := fun h => c h - d h - if h = 3 then a else 0
  have hq : ∀ k : ℕ, k ≤ 90 → |binEval 90 q k| ≤ E := by
    intro k hk
    refine le_trans (le_of_eq (congrArg abs ?_)) (hb k hk)
    simp [binEval, q, sub_mul, mul_sub, mul_ite, sum_sub_distrib, mul_comm]
  have hid : -(tilt n t d - tilt n t c - a * kernel n 3 t) = tilt n t q := by
    simp [tilt, q, sub_mul, ite_mul, sum_sub_distrib]
    ring
  rw [← abs_neg, hid]
  refine (abs_tilt_le n t q ht).trans ?_
  calc
    _ ≤ ∑ _h ∈ range (90+1), (2:ℝ)^90 * E := by
      refine sum_le_sum fun h hh => ?_
      have h90 : h ≤ 90 := Nat.le_of_lt_succ (mem_range.mp hh)
      have hpow : (2:ℝ)^h ≤ 2^90 := pow_le_pow_right₀ (by norm_num) h90
      exact (mul_le_of_le_one_right (abs_nonneg _) (kernel_bounds n h t ht).2).trans
        ((coeff_bound 90 q E hE hq h h90).trans (mul_le_mul_of_nonneg_right hpow hE))
    _ = 91 * 2^90 * E := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
      norm_num


end SteinerTime

#print axioms SteinerTime.tilt_early
#print axioms SteinerTime.tilt_gap
