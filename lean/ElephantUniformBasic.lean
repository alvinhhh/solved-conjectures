import ElephantInterpolationDefs

open MeasureTheory Real Set
noncomputable section
namespace Elephant.Interpolation

def U (x z y : ℝ) : ℝ := (Ioo (min x z) (max x z)).indicator (fun _ => |z-x|⁻¹) y
def UR (x z y : ℝ) : ℝ := (Icc (-1 : ℝ) 1).indicator (fun t => U x z t - U x z 0) y
variable {x z y : ℝ}

theorem measurable_U {α : Type*} [MeasurableSpace α] {f g h : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a => U (f a) (g a) (h a)) := by
  simp only [U, indicator, mem_Ioo]
  exact Measurable.ite ((measurableSet_lt (hf.min hg) hh).inter
    (measurableSet_lt hh (hf.max hg))) (continuous_abs.measurable.comp (hg.sub hf)).inv measurable_const

theorem measurable_UR {α : Type*} [MeasurableSpace α] {f g h : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a => UR (f a) (g a) (h a)) := by
  simp only [UR, indicator]
  exact Measurable.ite (hh measurableSet_Icc)
    ((measurable_U hf hg hh).sub (measurable_U hf hg measurable_const)) measurable_const

theorem U_nonneg (x z y : ℝ) : 0 ≤ U x z y :=
  indicator_nonneg (fun _ _ => by positivity) y

theorem U_diag (x y : ℝ) : U x x y = 0 := by simp [U]

theorem U_swap (x z : ℝ) : U x z = U z x := by
  unfold U
  rw [min_comm, max_comm, abs_sub_comm]

theorem UR_swap (x z : ℝ) : UR x z = UR z x := by
  unfold UR
  rw [U_swap x z]

theorem U_order (h : x ≤ z) : U x z = (Ioo x z).indicator (fun _ => (z-x)⁻¹) := by
  funext y
  simp [U, min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

theorem U_reflect (x z y : ℝ) : U (-z) (-x) (-y) = U x z y := by
  simp only [U, indicator, mem_Ioo, min_lt_iff, lt_max_iff, neg_lt_neg_iff, neg_sub_neg]
  simp only [or_comm, and_comm]

theorem UR_reflect (x z y : ℝ) : UR (-z) (-x) (-y) = UR x z y := by
  have hz := U_reflect x z 0
  rw [neg_zero] at hz
  simp only [UR, indicator, mem_Icc, neg_le, U_reflect, hz, neg_neg, and_comm]

theorem U_support (hx : |x| ≤ 1) (hz : |z| ≤ 1) (hy : 1 < |y|) : U x z y = 0 := by
  apply indicator_of_notMem
  intro h
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hz
  exact hy.not_ge (abs_le.mpr ⟨(le_min h₁ h₃).trans h.1.le, h.2.le.trans (max_le h₂ h₄)⟩)

theorem UR_support (x z : ℝ) (hy : 1 < |y|) : UR x z y = 0 :=
  indicator_of_notMem (s := Icc (-1 : ℝ) 1) (a := y) (fun h => hy.not_ge (abs_le.mpr h)) _

private theorem moment_lt (h : x < z) (n : ℕ) :
    moment (U x z) n = mix (atom x) (atom z) n := by
  rw [moment, U_order h.le, mix]
  simp only [atom, ← indicator_mul_right (Ioo x z) (fun t : ℝ => t^n) (fun _ => (z-x)⁻¹)]
  rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    integral_mul_const, ← intervalIntegral.integral_of_le h.le, integral_pow]
  have hs : (∑ i ∈ Finset.range (n+1), x^i * z^(n-i)) * (z-x) =
      z^(n+1) - x^(n+1) := by
    simpa only [Nat.add_sub_cancel] using
      (congrArg (fun t : ℝ => t * (z-x)) (geom_sum₂_comm x z (n+1))).trans
        (geom_sum₂_mul z x (n+1))
  rw [← hs, div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h.ne'), mul_one]

theorem U_moment (hne : x ≠ z) (n : ℕ) : moment (U x z) n = mix (atom x) (atom z) n := by
  rcases hne.lt_or_gt with h | h
  · exact moment_lt h n
  rw [U_swap, moment_lt h]
  unfold mix atom
  congr 1
  simpa only [Nat.add_sub_cancel] using geom_sum₂_comm z x (n+1)

theorem U_ae_ne (x : ℝ) : ∀ᵐ z : ℝ, x ≠ z := by
  simp [ae_iff]

theorem U_ae_off_diagonal : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact Filter.Eventually.of_forall U_ae_ne

end Elephant.Interpolation
