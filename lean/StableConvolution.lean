import StableIntegral
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StableModes

open Set Filter Real
open scoped Topology

open MeasureTheory

/-- A positive rate integrates from the left. A negative parameter represents
the negative of an exponential variable with the indicated absolute rate. -/
def ray (p x : ℝ) : Set ℝ := if 0 < p then Iic x else Ioi x

def smooth (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (|p| * exp (-(p*x))) * ∫ y in ray p x, exp (p*y) * f y

private theorem ray_meas (p x : ℝ) : MeasurableSet (ray p x) := by
  unfold ray
  split_ifs
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

theorem integrable_ray {f : ℝ → ℝ} (hf : Integrable f) (p x : ℝ) :
    IntegrableOn (fun y => exp (p*y) * f y) (ray p x) := by
  have hm : AEStronglyMeasurable (fun y => exp (p*y) * f y) volume :=
    (show Continuous (fun y => exp (p*y)) by fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  refine ((hf.norm.const_mul (exp (p*x))).integrableOn).mono' hm.restrict ?_
  filter_upwards [ae_restrict_mem (μ := volume) (ray_meas p x)] with y hy
  have w : p*y ≤ p*x := by
    by_cases h : 0 < p
    · rw [ray, ite_eq_left h] at hy
      exact mul_le_mul_of_nonneg_left hy h.le
    · rw [ray, ite_eq_right h] at hy
      exact mul_le_mul_of_nonpos_left (le_of_lt (show x < y from hy)) (not_lt.mp h)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr w) (norm_nonneg _)

private theorem translate_ray (p h x : ℝ) (u : ℝ → ℝ) :
    (∫ t in ray p (x+h), u t) = ∫ t in ray p x, u (t+h) := by
  rw [← integral_indicator (ray_meas p (x+h)), ← integral_indicator (ray_meas p x),
      ← integral_add_right_eq_self ((ray p (x+h)).indicator u) h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have mem : t+h ∈ ray p (x+h) ↔ t ∈ ray p x := by
    unfold ray
    split_ifs <;> simp
  change (ray p (x+h)).indicator u (t+h) = (ray p x).indicator (fun y => u (y+h)) t
  by_cases hx : t ∈ ray p x
  · rw [indicator_of_mem (mem.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (mt mem.mp hx), indicator_of_notMem hx]

theorem smooth_shift (p h x : ℝ) (f : ℝ → ℝ) :
    smooth p f (x+h) = smooth p (fun t => f (t+h)) x := by
  unfold smooth
  rw [translate_ray]
  have a : (fun t => exp (p*(t+h)) * f (t+h)) =
      (fun t => exp (p*h) * (exp (p*t) * f (t+h))) := by
    ext t
    rw [mul_add, exp_add]
    ring
  rw [a, integral_const_mul]
  rw [mul_add, neg_add, exp_add, exp_neg (p*h)]
  have nz := (exp_pos (p*h)).ne'
  field_simp

theorem commute {f : ℝ → ℝ} (hf : Integrable f) (p c h : ℝ) :
    diff c h (smooth p f) = smooth p (diff c h f) := by
  funext x
  rw [diff, smooth_shift]
  unfold smooth
  have a : (fun t => exp (p*t) * diff c h f t) =
      (fun t => exp (c*h)*(exp (p*t)*f (t+h)) - exp (p*t)*f t) := by
    ext t
    rw [diff]
    ring
  rw [a, integral_sub ((integrable_ray (hf.comp_add_right h) p x).const_mul _)
    (integrable_ray hf p x), integral_const_mul]
  ring

theorem smooth_sign {u : ℝ → ℝ} (hu : Integrable u) (hs : NoMinusPlusMinus u)
    {p : ℝ} (hp : p ≠ 0) : NoMinusPlusMinus (smooth p u) := by
  have a := reweight (fun x => exp_pos (p*x)) hs
  have b : NoMinusPlusMinus (fun x => ∫ y in ray p x, exp (p*y) * u y) := by
    have i := integrable_ray hu p
    unfold ray at i ⊢
    by_cases h : 0 < p
    · simp only [ite_eq_left h] at i ⊢
      exact prefix_sign i a
    · simp only [ite_eq_right h] at i ⊢
      exact suffix_sign i a
  exact reweight (fun x => mul_pos (abs_pos.mpr hp) (exp_pos (-(p*x)))) b


end StableModes

#print axioms StableModes.ray
#print axioms StableModes.smooth
#print axioms StableModes.integrable_ray
#print axioms StableModes.smooth_shift
#print axioms StableModes.commute
#print axioms StableModes.smooth_sign
