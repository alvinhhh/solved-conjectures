import ElephantTail

open MeasureTheory Real Set
noncomputable section
namespace Elephant.Inversion

variable {h : ℝ → ℝ} {b l : ℝ} {S : Set ℝ}

/-- Adapter for densities specified on either Ioi 0 or Ici 0. -/
theorem weighted_indicator (hm : Measurable h) (hS : MeasurableSet S)
    (hpos : S ⊆ Ici (0 : ℝ)) (hi : IntegrableOn (tilt b h) S) :
    Weighted b (S.indicator h) := by
  refine ⟨hm.indicator hS, fun t ht => indicator_of_notMem
    (fun htS => (not_le.mpr ht) (hpos htS)) _, ?_⟩
  have he : tilt b (S.indicator h) = S.indicator (tilt b h) := by
    ext t
    by_cases ht : t ∈ S <;> simp [tilt, ht]
  rw [he]
  exact (integrable_indicator_iff hS).mpr hi

theorem lap_indicator (hS : MeasurableSet S) (h : ℝ → ℝ) (s : ℝ) :
    lap (S.indicator h) s = ∫ t in S, exp (-s*t) * h t := by
  rw [lap, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ S <;> simp [tilt, ht]

theorem wnorm_indicator (hS : MeasurableSet S) (h : ℝ → ℝ) (b : ℝ) :
    wnorm b (S.indicator h) = ∫ t in S, exp (b*t) * |h t| := by
  rw [wnorm, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ S <;> simp [tilt, ht, abs_mul, abs_of_pos (exp_pos _)]

theorem lap_zero (h : ℝ → ℝ) : lap h 0 = ∫ t, h t := by
  simp [lap, tilt]

theorem Weighted.lap_Ici (hh : Weighted b h) (s : ℝ) :
    lap h s = ∫ t in Ici (0 : ℝ), exp (-s*t) * h t := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [hh.neg t (lt_of_not_ge ht), mul_zero]

theorem Weighted.wnorm_Ici (hh : Weighted b h) :
    wnorm b h = ∫ t in Ici (0 : ℝ), exp (b*t) * |h t| := by
  unfold wnorm
  simp only [tilt, abs_mul, abs_of_pos (exp_pos _)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [hh.neg t (lt_of_not_ge ht), abs_zero, mul_zero]

/-- Absolute integrability of each tail section, including the endpoint t = 0. -/
theorem Weighted.tail_section (hh : Weighted b h) (hl : l ≤ b) (t : ℝ) :
    IntegrableOn (fun u => exp (l*(u-t)) * h u) (Ici t) := by
  have he : (fun u => exp (l*(u-t)) * h u) = fun u => exp (-l*t) * tilt l h u := by
    ext u
    unfold tilt
    rw [← mul_assoc, ← exp_add, show -l*t+l*u = l*(u-t) by ring]
  rw [he]
  exact ((hh.lower hl).int.const_mul _).integrableOn

end Elephant.Inversion
