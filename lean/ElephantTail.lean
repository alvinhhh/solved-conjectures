import ElephantWeighted

open MeasureTheory Real Set Filter
noncomputable section
namespace Elephant.Inversion

variable {a b l r c d s : ℝ} {h : ℝ → ℝ}

/-- Kernel after multiplication of the tail density by exp(a t). -/
def triangle (a l : ℝ) (h : ℝ → ℝ) (t u : ℝ) : ℝ :=
  (Icc 0 u).indicator (fun x => exp ((a-l)*x) * tilt l h u) t

def tail (l : ℝ) (h : ℝ → ℝ) (t : ℝ) := ∫ u, triangle 0 l h t u

def removed (r l : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  h t + (l-r) * tail l h t

theorem triangle_meas (a l : ℝ) (hm : Measurable h) :
    Measurable (Function.uncurry (triangle a l h)) := by
  have ht : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have hf : Measurable (fun p : ℝ × ℝ => exp ((a-l)*p.1) * tilt l h p.2) :=
    (by have := tilt_meas l hm; fun_prop)
  exact hf.indicator ht

theorem triangle_section (a l : ℝ) (h : ℝ → ℝ) (u : ℝ) :
    Integrable (fun t => triangle a l h t u) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact (show Continuous (fun x => exp ((a-l)*x) * tilt l h u) by fun_prop).integrableOn_Icc

theorem triangle_eval (hn : ∀ u, u < 0 → h u = 0) (ha : a ≠ l) (u : ℝ) :
    (∫ t, triangle a l h t u) = (tilt a h u - tilt l h u) / (a-l) := by
  unfold triangle
  rw [integral_indicator measurableSet_Icc]
  by_cases hu : u < 0
  · simp [tilt, hn u hu]
  rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_not_gt hu),
    intervalIntegral.integral_comp_mul_left exp (sub_ne_zero.mpr ha),
    integral_exp, mul_zero, exp_zero, smul_eq_mul]
  unfold tilt
  have he : exp ((a-l)*u) * exp (l*u) = exp (a*u) := by
    rw [← exp_add, show (a-l)*u+l*u = a*u by ring]
  rw [div_eq_inv_mul, mul_assoc, sub_mul, one_mul, ← mul_assoc (exp ((a-l)*u)), he]

theorem triangle_abs (a l : ℝ) (h : ℝ → ℝ) (t u : ℝ) :
    |triangle a l h t u| = triangle a l (fun x => |h x|) t u := by
  by_cases ht : t ∈ Icc 0 u
  · simp only [triangle, indicator_of_mem ht, tilt, abs_mul, abs_of_pos (exp_pos _)]
  simp [triangle, indicator_of_notMem ht]

theorem tilt_abs (b : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    tilt b (fun x => |h x|) t = |tilt b h t| := by
  simp only [tilt, abs_mul, abs_of_pos (exp_pos _)]

theorem triangle_norm_eval (hn : ∀ u, u < 0 → h u = 0) (ha : a ≠ l) (u : ℝ) :
    (∫ t, ‖triangle a l h t u‖) = (|tilt a h u| - |tilt l h u|) / (a-l) := by
  simp only [Real.norm_eq_abs, triangle_abs]
  rw [triangle_eval (h := fun x => |h x|) (by intro x hx; simp [hn x hx]) ha,
    tilt_abs, tilt_abs]

theorem Weighted.triangle_int (hh : Weighted b h) (ha : a ≤ b) (hl : l ≤ b)
    (hne : a ≠ l) :
    Integrable (Function.uncurry (triangle a l h)) (volume.prod volume) := by
  refine (integrable_prod_iff' (triangle_meas a l hh.meas).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (triangle_section a l h), ?_⟩
  simp only [Function.uncurry_apply_pair, triangle_norm_eval hh.neg hne]
  exact ((hh.lower ha).int.abs.sub (hh.lower hl).int.abs).div_const _

theorem tilt_tail (a l : ℝ) (h : ℝ → ℝ) :
    tilt a (tail l h) = fun t => ∫ u, triangle a l h t u := by
  ext t
  unfold tilt tail
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  by_cases ht : t ∈ Icc 0 u
  · simp only [triangle, indicator_of_mem ht]
    rw [← mul_assoc, ← exp_add, show a*t+(0-l)*t = (a-l)*t by ring]
  simp [triangle, indicator_of_notMem ht]

theorem tail_eq (l : ℝ) (h : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    tail l h t = ∫ u in Ici t, exp (l*(u-t)) * h u := by
  rw [tail, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : t ≤ u
  · rw [triangle, indicator_of_mem (show t ∈ Icc 0 u from ⟨ht,hu⟩),
        indicator_of_mem (show u ∈ Ici t from hu)]
    unfold tilt
    rw [← mul_assoc, ← exp_add, show (0-l)*t+l*u = l*(u-t) by ring]
  simp [triangle, mem_Icc, hu]

theorem Weighted.tail_weighted (hh : Weighted b h) (hl : l < b) :
    Weighted b (tail l h) := by
  refine ⟨((triangle_meas 0 l hh.meas).stronglyMeasurable.integral_prod_right
    (ν := volume)).measurable, ?_, ?_⟩
  · intro t ht
    simp [tail, triangle, not_le.mpr ht]
  rw [tilt_tail]
  exact (hh.triangle_int le_rfl hl.le hl.ne').integral_prod_left

theorem Weighted.tail_transform (hh : Weighted b h) (ha : a ≤ b) (hl : l ≤ b)
    (hne : a ≠ l) :
    (∫ t, tilt a (tail l h) t) = ((∫ t, tilt a h t) - ∫ t, tilt l h t) / (a-l) := by
  rw [tilt_tail, integral_integral_swap (hh.triangle_int ha hl hne)]
  simp_rw [triangle_eval hh.neg hne]
  rw [integral_div, integral_sub (hh.lower ha).int (hh.lower hl).int]

theorem Weighted.lap_tail (hh : Weighted b h) (hl : l ≤ b) (hs : -s ≤ b)
    (hne : 0 < s+l) :
    lap (tail l h) s = (lap h (-l) - lap h s) / (s+l) := by
  unfold lap
  rw [neg_neg, hh.tail_transform hs hl (by linarith),
    show -s-l = -(s+l) by ring, div_neg, ← neg_div, neg_sub]

theorem Weighted.abs (hh : Weighted b h) : Weighted b (fun t => |h t|) := by
  refine ⟨continuous_abs.measurable.comp hh.meas, fun t ht => by simp [hh.neg t ht], ?_⟩
  rw [show tilt b (fun x => |h x|) = fun t => |tilt b h t| from funext (tilt_abs _ _)]
  exact hh.int.abs

theorem Weighted.tail_norm (hh : Weighted b h) (hl : l < b) :
    wnorm b (tail l h) ≤ (wnorm b h - wnorm l h) / (b-l) := by
  have hbound := hh.abs.tail_transform le_rfl hl.le hl.ne'
  simp only [tilt_abs] at hbound
  unfold wnorm
  rw [← hbound]
  refine integral_mono (hh.tail_weighted hl).int.abs (hh.abs.tail_weighted hl).int ?_
  intro t
  rw [tilt_tail, tilt_tail]
  simpa only [triangle_abs] using (abs_integral_le_integral_abs
    (μ := volume) (f := fun u => triangle b l h t u))

theorem Weighted.removed_weighted (hh : Weighted b h) (hl : l < b) (r : ℝ) :
    Weighted b (removed r l h) :=
  hh.add ((hh.tail_weighted hl).scale _)

theorem Weighted.removed_norm (hh : Weighted b h) (hl : l < b) (r : ℝ) :
    wnorm b (removed r l h) ≤ (1 + |l-r| / (b-l)) * wnorm b h := by
  refine (hh.norm_add ((hh.tail_weighted hl).scale (l-r))).trans ?_
  rw [wnorm_scale, add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    ((hh.tail_norm hl).trans (div_le_div_of_nonneg_right
      (sub_le_self _ (wnorm_nonneg _ _)) (sub_nonneg.mpr hl.le))) (abs_nonneg _)) _

theorem Weighted.lap_removed (hh : Weighted b h) (hl : l < b) (hs : -s ≤ b)
    (hne : 0 < s+l) (r : ℝ) :
    lap (removed r l h) s = lap h s + (r-l) * (lap h s - lap h (-l)) / (s+l) := by
  unfold removed
  rw [hh.lap_add ((hh.tail_weighted hl).scale _) hs, lap_scale, hh.lap_tail hl.le hs hne]
  ring

theorem Weighted.factor (hh : Weighted b h) (hl : l < b) (hs : -s ≤ b)
    (hsl : 0 < s+l) (hsr : 0 < s+r)
    (hroot : (r-l)*(c+lap h (-l))+d = 0) :
    denom c r d h s = (s+l)/(s+r) * (c + lap (removed r l h) s) := by
  rw [denom, hh.lap_removed hl hs hsl, show d = -((r-l)*(c+lap h (-l))) by linarith]
  field_simp
  ring

end Elephant.Inversion
