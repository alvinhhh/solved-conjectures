import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set

namespace HazardPrefix

/-- Before the switch, compare the integrands directly. After the switch,
the tail has the reverse order, so the total comparison suffices. -/
theorem prefix_of_one_switch {x y : ℝ → ℝ} {s T : ℝ}
    (hx : IntervalIntegrable x volume 0 T)
    (hy : IntervalIntegrable y volume 0 T)
    (hleft : ∀ u ∈ Icc 0 s, y u ≤ x u)
    (hright : ∀ u ∈ Icc s T, x u ≤ y u)
    (htotal : (∫ u in (0 : ℝ)..T, y u) ≤ ∫ u in (0 : ℝ)..T, x u)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∫ u in (0 : ℝ)..t, y u) ≤ ∫ u in (0 : ℝ)..t, x u := by
  have hfront : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  rcases le_total t s with hts | hst
  · exact intervalIntegral.integral_mono_on ht.1 (hy.mono_set hfront) (hx.mono_set hfront)
      (fun u hu => hleft u ⟨hu.1, hu.2.trans hts⟩)
  · have hback : uIcc t T ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.2, uIcc_of_le (ht.1.trans ht.2)]
      exact Icc_subset_Icc ht.1 le_rfl
    have htail := intervalIntegral.integral_mono_on ht.2 (hx.mono_set hback)
      (hy.mono_set hback) (fun u hu => hright u ⟨hst.trans hu.1, hu.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hy.mono_set hfront)
          (hy.mono_set hback),
        ← intervalIntegral.integral_add_adjacent_intervals (hx.mono_set hfront)
          (hx.mono_set hback)] at htotal
    exact le_of_add_le_add_right (htotal.trans (add_le_add le_rfl htail))

/-- A single crossing of nonnegative hazards controls both cumulative hazards
and their integrated powers when each total has the required order. -/
theorem prefix_and_rpow_of_one_switch {x y : ℝ → ℝ} {s T r : ℝ}
    (hs : s ∈ Icc 0 T) (hr : 0 < r)
    (hx0 : ∀ u ∈ Icc 0 T, 0 ≤ x u) (hy0 : ∀ u ∈ Icc 0 T, 0 ≤ y u)
    (hx : IntervalIntegrable x volume 0 T)
    (hy : IntervalIntegrable y volume 0 T)
    (hxr : IntervalIntegrable (fun u => x u ^ r) volume 0 T)
    (hyr : IntervalIntegrable (fun u => y u ^ r) volume 0 T)
    (hleft : ∀ u ∈ Icc 0 s, y u ≤ x u)
    (hright : ∀ u ∈ Icc s T, x u ≤ y u)
    (htotal : (∫ u in (0 : ℝ)..T, y u) ≤ ∫ u in (0 : ℝ)..T, x u)
    (htotalr : (∫ u in (0 : ℝ)..T, y u ^ r) ≤ ∫ u in (0 : ℝ)..T, x u ^ r)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ((∫ u in (0 : ℝ)..t, y u) ≤ ∫ u in (0 : ℝ)..t, x u) ∧
    ((∫ u in (0 : ℝ)..t, y u ^ r) ≤ ∫ u in (0 : ℝ)..t, x u ^ r) := by
  refine ⟨prefix_of_one_switch hx hy hleft hright htotal t ht,
    prefix_of_one_switch (s := s) hxr hyr ?_ ?_ htotalr t ht⟩
  · intro u hu
    exact Real.rpow_le_rpow (hy0 u ⟨hu.1, hu.2.trans hs.2⟩) (hleft u hu) hr.le
  · intro u hu
    exact Real.rpow_le_rpow (hx0 u ⟨hs.1.trans hu.1, hu.2⟩) (hright u hu) hr.le

end HazardPrefix
