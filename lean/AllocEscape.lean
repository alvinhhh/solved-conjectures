import AllocBounds

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

/-- Pushing the larger size sufficiently far rules out every higher target. -/
theorem escape {u k : ℝ} (hu : 0 < u) (hk : u < k) :
    ∀ᶠ v in atTop, phi u v < k := by
  have hg := Real.tendsto_mul_exp_add_div_pow_atTop 1 (-1) 2 one_pos
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hg.eventually (eventually_gt_atTop (F u / (k-u)))] with v hv hh
  change F u / (k-u) < (1 * Real.exp v + -1) / v^2 at hh
  rw [one_mul, ← sub_eq_add_neg, div_lt_div_iff₀ (sub_pos.mpr hk) (pow_pos hv 2)] at hh
  have he : v * F u < (k-u) * F v := by
    change v * F u < (k-u) * ((Real.exp v - 1)/v)
    rw [← mul_div_assoc, lt_div_iff₀ hv]
    linarith only [hh]
  rw [phi, div_lt_iff₀ (add_pos (F_pos hu) (F_pos hv))]
  linarith only [he, mul_pos (hu.trans hk) (F_pos hu)]

theorem escape_nat {u k t : ℝ} (hu : 0 < u) (hk : u < k) (ht : 0 < t) :
    ∀ᶠ d : ℕ in atTop, phi u (d*t) < k :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const ht).eventually (escape hu hk)

#print axioms escape
#print axioms escape_nat
end SeriesAllocation
