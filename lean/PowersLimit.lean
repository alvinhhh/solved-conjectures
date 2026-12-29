import PowersCore

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open Real Filter Set
open scoped Topology

private theorem lc_div_const {f : ℝ → ℝ} (hf : LC f) {h : ℝ} (hh : 0 < h) :
    LC (fun t => f t / h) := by
  intro x y z hxy hyz hx hz
  have px := (div_pos_iff_of_pos_right hh).mp hx
  have pz := (div_pos_iff_of_pos_right hh).mp hz
  obtain ⟨py, hs⟩ := hf x y z hxy hyz px pz
  refine ⟨div_pos py hh, ?_⟩
  simp only [log_div px.ne' hh.ne', log_div py.ne' hh.ne', log_div pz.ne' hh.ne',
    sub_sub_sub_cancel_right]
  exact hs

theorem logconcave_limit {H g : ℝ → ℝ} (hl : LogWindows H)
    (lim : ∀ x : ℝ, Tendsto (fun h : ℝ => window H h x / h) (𝓝[>] 0) (𝓝 (g x))) :
    LC g := by
  intro x y z hxy hyz hx hz
  let F := fun h t : ℝ => window H h t / h
  obtain ⟨c, hc, hmin⟩ := exists_between (lt_min hx hz)
  have ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), c ≤ F h y ∧
      (y-x)*(log (F h z) - log (F h y)) ≤ (z-y)*(log (F h y) - log (F h x)) := by
    filter_upwards [self_mem_nhdsWithin,
      (lim x).eventually_const_lt (hmin.trans_le (min_le_left _ _)),
      (lim z).eventually_const_lt (hmin.trans_le (min_le_right _ _))] with h hh hcx hcz
    have hp : 0 < h := hh
    have hf : LC (F h) := lc_div_const (hl h hp) hp
    obtain ⟨py, hs⟩ := hf x y z hxy hyz (hc.trans hcx) (hc.trans hcz)
    refine ⟨?_, hs⟩
    -- A strict dip would give opposite signs to the two sides of the slope inequality.
    by_contra! hy
    have left := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (log_lt_log py (hy.trans hcz)))
    have right := mul_neg_of_pos_of_neg (sub_pos.mpr hyz)
      (sub_neg.mpr (log_lt_log py (hy.trans hcx)))
    exact (not_lt_of_ge hs) (right.trans left)
  have hy : 0 < g y := hc.trans_le (ge_of_tendsto (lim y) (ev.mono fun _ he => he.1))
  have ly := (lim y).log hy.ne'
  exact ⟨hy, le_of_tendsto_of_tendsto
    ((((lim z).log hz.ne').sub ly).const_mul (y-x))
    ((ly.sub ((lim x).log hx.ne')).const_mul (z-y))
    (ev.mono fun _ he => he.2)⟩

end PowerLaw
