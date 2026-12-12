import MixtureFamily
import MixtureExample

/-! An exact criterion for one specified weight vector, and the sharp
cutoff when the lower component is uniform on an arbitrary interval. -/
set_option autoImplicit false
noncomputable section
namespace DisjointMixture
open MeasureTheory Set

variable {ι : Type*} [Fintype ι]

theorem prescribed_iff (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hi : ∀ i, Integrable (fun u : ℝ => u) (μ i))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    DGMRL (many μ w) ↔ ∀ x y : ℝ, 0 < x → x < y →
      0 ≤ ∑ i, ∑ j, w i * w j *
        (y * S (μ i) y * T (μ j) x - x * S (μ i) x * T (μ j) y) := by
  let : IsProbabilityMeasure (many μ w) := many_prob μ w hw hs
  rw [dgmrl_iff_determinant _ (many_integrable μ w hi)]
  have he (x y : ℝ) :
      y * S (many μ w) y * T (many μ w) x - x * S (many μ w) x * T (many μ w) y =
      ∑ i, ∑ j, w i * w j *
        (y * S (μ i) y * T (μ j) x - x * S (μ i) x * T (μ j) y) := by
    rw [many_S μ w hw, many_S μ w hw, many_T μ w hw hi, many_T μ w hw hi]
    rw [Finset.mul_sum _ _ y, Finset.mul_sum _ _ x, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]

theorem uniform_cutoff {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {a b t : ℝ} (hs : Split ν η b) (ha : 0 ≤ a) (hab : a < b)
    (hu : ∀ x : ℝ, 0 < x → x ≤ b → S ν x = (b - max a x) / (b-a))
    (ht : 0 < t) :
    DGMRL (mixture ν η t) ↔ t*b*(average η-b) ≤ average η*(b-a) := by
  have hwidth := sub_pos.mpr hab
  have hd (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y ≤ b) :
      ν.real (Ioc x y) = (max a y - max a x) / (b-a) := by
    rw [← S_diff ν hxy.le, hu x hx (hxy.le.trans hy), hu y (hx.trans hxy) hy]
    ring
  have hmax (x y : ℝ) (hxy : x < y) : max a y - max a x ≤ y-x := by
    rcases le_total y a with he|he
    · rw [max_eq_left he, max_eq_left (hxy.le.trans he)]
      linarith
    · rw [max_eq_right he]
      exact sub_le_sub_left (le_max_right a x) y
  have hc : Chords ν b := by
    intro x y hx hxy hy
    rw [hd x y hx hxy hy, hu y (hx.trans hxy) hy]
    rcases le_total y a with he|he
    · rw [max_eq_left he, max_eq_left (hxy.le.trans he), sub_self, zero_div, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr hxy.le) (div_nonneg hwidth.le hwidth.le)
    · rw [max_eq_right he, ← mul_div_assoc, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hwidth.le
      rw [mul_comm (y-x)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right a x) y) (sub_nonneg.mpr hy)
  rw [cutoff_iff hs hc ht]
  have hμ := average_gt hs
  have hp : 0 < t*b*(average η-b) := mul_pos (mul_pos ht hs.pos) (sub_pos.mpr hμ)
  constructor
  · intro h
    obtain ⟨x, hax, hxb⟩ := exists_between hab
    have hx := ha.trans_lt hax
    have hv := h x b hx hxb le_rfl
    rw [hd x b hx hxb le_rfl, max_eq_right hab.le, max_eq_right hax.le,
        ← mul_div_assoc, div_le_iff₀ hwidth] at hv
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hxb)
    linarith only [hv]
  · intro h x y hx hxy hy
    rw [hd x y hx hxy hy, ← mul_div_assoc, div_le_iff₀ hwidth]
    exact (mul_le_mul_of_nonneg_left (hmax x y hxy) hp.le).trans
      ((mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy.le)).trans_eq (by ring))

#print axioms prescribed_iff
#print axioms uniform_cutoff
end DisjointMixture
