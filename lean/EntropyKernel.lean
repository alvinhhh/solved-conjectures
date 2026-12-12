import Mathlib.Analysis.Convex.Slope
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace EntropyVector

open Set

def kernel (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (y * f x - x * f y) / (y - x)

theorem kernel_comm (f : ℝ → ℝ) (x y : ℝ) :
    kernel f x y = kernel f y x := by
  unfold kernel
  simpa only [neg_sub] using
    (neg_div_neg_eq (y * f x - x * f y) (y - x)).symm

theorem kernel_diag (f : ℝ → ℝ) (x : ℝ) : kernel f x x = 0 := by
  simp [kernel]

theorem kernel_mul (f : ℝ → ℝ) (x y : ℝ) :
    kernel f x y * (y - x) = y * f x - x * f y := by
  by_cases hxy : x = y
  · subst y
    simp [kernel]
  · unfold kernel
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hxy))

variable {f : ℝ → ℝ} {x y : ℝ}

private theorem kernel_nonneg_of_lt
    (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : 0 ≤ f 0)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxy : x < y) : 0 ≤ kernel f x y := by
  have hypos : 0 < y := lt_of_le_of_lt hx.1 hxy
  have hyne : y ≠ 0 := ne_of_gt hypos
  have hratio : x / y ≤ 1 := (div_le_one hypos).2 hxy.le
  have hweight : 0 ≤ 1 - x / y := sub_nonneg.mpr hratio
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc := hf.2 hzero hy hweight (div_nonneg hx.1 hy.1)
    (show (1 - x / y) + x / y = 1 by ring)
  have hc' : (1 - x / y) * f 0 + (x / y) * f y ≤ f x := by
    simpa only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ x hyne] using hc
  have hscaled := mul_le_mul_of_nonneg_left hc' hy.1
  have hidentity :
      y * ((1 - x / y) * f 0 + (x / y) * f y) =
        (y - x) * f 0 + x * f y := by
    field_simp [hyne]
  rw [hidentity] at hscaled
  have hterm := mul_nonneg (sub_nonneg.mpr hxy.le) h0
  unfold kernel
  exact div_nonneg (by linarith only [hscaled, hterm]) (sub_nonneg.mpr hxy.le)

theorem kernel_nonneg
    (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : 0 ≤ f 0)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ kernel f x y := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact kernel_nonneg_of_lt hf h0 hx hy hxy
  · subst y
    simp [kernel]
  · rw [kernel_comm]
    exact kernel_nonneg_of_lt hf h0 hy hx hyx

theorem kernel_bound
    (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : 0 ≤ f 0)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hlt : x < 1) :
    kernel f x y ≤ f y - y * ((f 1 - f x) / (1 - x)) := by
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hxy : x = y
  · subst y
    have hidentity :
        kernel f x 1 = f x - x * ((f 1 - f x) / (1 - x)) := by
      unfold kernel
      field_simp [ne_of_gt (sub_pos.mpr hlt)]
      ring
    rw [kernel_diag, ← hidentity]
    exact kernel_nonneg hf h0 hx hone
  · have hs := hf.neg.secant_mono hx hy hone (Ne.symm hxy) (ne_of_gt hlt) hy.2
    have hneg (a b c : ℝ) : (-a - -b) / c = -((a - b) / c) := by ring
    simp only [Pi.neg_apply, hneg, neg_le_neg_iff] at hs
    calc
      kernel f x y = f y - y * ((f y - f x) / (y - x)) := by
        unfold kernel
        field_simp [sub_ne_zero.mpr (Ne.symm hxy)]
        ring
      _ ≤ f y - y * ((f 1 - f x) / (1 - x)) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hs hy.1) (f y)

#print axioms kernel
#print axioms kernel_comm
#print axioms kernel_diag
#print axioms kernel_mul
#print axioms kernel_nonneg
#print axioms kernel_bound

end EntropyVector

end
