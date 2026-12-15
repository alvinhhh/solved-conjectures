import DirectionModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

variable {a b c t j k : ℝ}

def peak (a b j k : ℝ) := Real.log (k/j) / (b-a)

theorem peak_eq (hab : a < b) (hj : 0 < j) (hk : 0 < k) :
    j * Real.exp (b * peak a b j k) = k * Real.exp (a * peak a b j k) := by
  have h : (b-a) * peak a b j k = Real.log (k/j) :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  rw [show b * peak a b j k = Real.log (k/j) + a * peak a b j k by linarith only [h],
    Real.exp_add, Real.exp_log (div_pos hk hj)]
  field_simp

theorem exp_chord (ha : 0 < a) (hab : a < b) (r : ℝ) :
    b * Real.exp (a*r) - a * Real.exp (b*r) ≤ b-a := by
  have hh := sub_pos.mpr hab
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((b-a)*r)) ha.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a*r))) hh.le
  have h₃ := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (Real.exp_pos (a*r)).le
  rw [add_mul (a * Real.exp _) _ _, mul_assoc a, mul_assoc (b-a),
    ← Real.exp_add, show (b-a)*r+a*r = b*r by ring, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero] at h₃
  linarith only [h₃]

theorem maximum (ha : 0 < a) (hab : a < b) (hj : 0 < j) (hk : 0 < k) (s : ℝ) :
    b*k*Real.exp (a*s) - a*j*Real.exp (b*s) ≤
      (b-a)*k*Real.exp (a * peak a b j k) := by
  let p := peak a b j k
  have hh := mul_le_mul_of_nonneg_right (exp_chord ha hab (s-p))
    (mul_pos hk (Real.exp_pos (a*p))).le
  have h₁ : Real.exp (a*(s-p)) * Real.exp (a*p) = Real.exp (a*s) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₂ : Real.exp (b*(s-p)) * Real.exp (b*p) = Real.exp (b*s) := by
    rw [← Real.exp_add]; congr 1; ring
  have he : j * Real.exp (b*p) = k * Real.exp (a*p) := peak_eq hab hj hk
  have hm := congrArg (fun z => a * Real.exp (b*(s-p)) * z) he
  change _ ≤ (b-a)*k*Real.exp (a*p)
  rw [← h₁, ← h₂]
  linarith only [hh, hm]

theorem score_cap {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    phi (a*t) (b*t) ≤ c*t ↔
      b*(b-c)*Real.exp (a*t) - a*(c-a)*Real.exp (b*t) ≤ (a+b)*(a+b-c) := by
  rw [phi, div_le_iff₀ (add_pos (F_pos (mul_pos ha ht)) (F_pos (mul_pos hb ht)))]
  unfold F
  field_simp
  constructor <;> intro h <;> linarith only [h]

#print axioms peak
#print axioms peak_eq
#print axioms exp_chord
#print axioms maximum
#print axioms score_cap
end SeriesAllocation
