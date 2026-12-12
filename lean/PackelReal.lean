import PackelBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Packel

/-- The supremum remains exactly two when bounds range over the reals. -/
theorem sharp_real : IsLUB ((fun q : ℚ => (q:ℝ)) '' ratios) 2 := by
  constructor
  · rintro _ ⟨r,hr,rfl⟩
    change (r:ℝ) ≤ 2
    exact_mod_cast (show r ≤ 2 from sharp_bound.1 hr)
  · intro x hx
    by_contra! h
    obtain ⟨q,hxq,hq⟩ := exists_rat_btwn h
    have hq' : q < 2 := by exact_mod_cast hq
    apply (not_le_of_gt hq')
    apply sharp_bound.2
    intro r hr
    have hx' : (r:ℝ) ≤ x := hx ⟨r,hr,rfl⟩
    exact_mod_cast hx'.trans hxq.le

#print axioms Packel.sharp_real
end Packel
