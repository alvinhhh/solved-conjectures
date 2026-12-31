import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set
open scoped Topology

namespace DispersiveMove

/-- Opposite derivative signs along two parallel paths give a fixed pair of
interior probabilities whose quantile gap strictly shrinks to the right. -/
theorem quantile_gap_shrinks
    (F Q : ℝ → ℝ → ℝ) {r0 x1 x2 c d1 d2 : ℝ}
    (hx : x1 < x2) (hp1 : F r0 x1 ∈ Ioo 0 1) (hp2 : F r0 x2 ∈ Ioo 0 1)
    (hbase : StrictMono (F r0))
    (hreg : ∀ᶠ h in 𝓝[≥] (0 : ℝ), Monotone (F (r0 + h)) ∧
      ∀ p ∈ Ioo 0 1, F (r0 + h) (Q (r0 + h) p) = p)
    (hd1 : HasDerivAt (fun h => F (r0 + h) (x1 - c * h)) d1 0)
    (hd2 : HasDerivAt (fun h => F (r0 + h) (x2 - c * h)) d2 0)
    (hneg : d1 < 0) (hpos : 0 < d2) :
    F r0 x1 < F r0 x2 ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        Q (r0 + h) (F r0 x2) - Q (r0 + h) (F r0 x1) <
          Q r0 (F r0 x2) - Q r0 (F r0 x1) := by
  refine ⟨hbase hx, ?_⟩
  have hinv : ∀ p ∈ Ioo 0 1, F r0 (Q r0 p) = p := by
    simpa only [add_zero] using (hreg.self_of_nhdsWithin self_mem_Ici).2
  have hq1 : Q r0 (F r0 x1) = x1 := hbase.injective (hinv _ hp1)
  have hq2 : Q r0 (F r0 x2) = x2 := hbase.injective (hinv _ hp2)
  have hs1 := (hasDerivAt_iff_tendsto_slope_left_right.mp hd1).2.eventually
    (gt_mem_nhds hneg)
  have hs2 := (hasDerivAt_iff_tendsto_slope_left_right.mp hd2).2.eventually
    (lt_mem_nhds hpos)
  filter_upwards [hreg.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
    hs1, hs2, eventually_mem_nhdsWithin] with h hF hl hu (hh : 0 < h)
  have hlow : F (r0 + h) (x1 - c * h) < F r0 x1 := by
    simpa only [add_zero, mul_zero, sub_zero] using
      (slope_neg_iff_of_le (f := fun t => F (r0 + t) (x1 - c * t)) hh.le).mp hl
  have hupp : F r0 x2 < F (r0 + h) (x2 - c * h) := by
    simpa only [add_zero, mul_zero, sub_zero] using
      (slope_pos_iff_of_le (f := fun t => F (r0 + t) (x2 - c * t)) hh.le).mp hu
  have hlq : x1 - c * h < Q (r0 + h) (F r0 x1) := by
    apply hF.1.reflect_lt
    rw [hF.2 _ hp1]
    exact hlow
  have huq : Q (r0 + h) (F r0 x2) < x2 - c * h := by
    apply hF.1.reflect_lt
    rw [hF.2 _ hp2]
    exact hupp
  rw [hq1, hq2]
  simpa only [sub_sub_sub_cancel_right] using sub_lt_sub huq hlq

end DispersiveMove
