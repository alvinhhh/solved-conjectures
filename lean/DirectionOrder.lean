import DirectionDensity
import DirectionStrict
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection
open Set Filter Topology

/-- Universal likelihood-ratio comparison along the positive ray of direction (1,c). -/
def Good (c : ℝ) : Prop :=
  ∀ a b h : ℝ, 0 < a → a < b → 0 < h → a + h ≤ b + c*h →
    MonotoneOn (fun t => density a b t / density (a+h) (b+c*h) t) (Ioi 0)

def Strong (c : ℝ) : Prop :=
  ∀ a b h : ℝ, 0 < a → a < b → 0 < h → a + h ≤ b + c*h →
    StrictMonoOn (fun t => density a b t / density (a+h) (b+c*h) t) (Ioi 0)

private theorem compare_at_one {c x y h : ℝ} (hc : Good c)
    (hx : 0 < x) (hxy : x < y) (hh : 0 < h) (he : x+h ≤ y+c*h) :
    phi x y ≤ phi (x+h) (y+c*h) := by
  have hy := hx.trans hxy
  have hu := add_pos hx hh
  have hv := hu.trans_le he
  have hm := hc x y h hx hxy hh he
  have hd := hm.derivWithin_nonneg (x := 1)
  rw [derivWithin_of_isOpen isOpen_Ioi (show (1 : ℝ) ∈ Ioi 0 by exact mem_Ioi.mpr one_pos),
    (ratio_deriv hx hy hu hv one_pos).deriv] at hd
  simp only [mul_one, div_one] at hd
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hd
    (div_pos (density_pos hx hy one_pos) (density_pos hu hv one_pos)))

theorem good_feasible {c : ℝ} (hc : Good c) : Feasible c := by
  intro x y hx hxy
  have hy := hx.trans hxy
  have ha : ContinuousAt (fun h : ℝ => x + h) 0 := by fun_prop
  have hb : ContinuousAt (fun h : ℝ => y + c*h) 0 := by fun_prop
  have he : ∀ᶠ h : ℝ in 𝓝 0, x+h < y+c*h :=
    ha.eventually_lt hb (by simpa using hxy)
  have hd := line_deriv (x := x) (y := y) (c := c) (t := 0)
    (by simpa using hx) (by simpa using hy)
  have hl : 0 ≤ L c x y / (F x + F y)^2 := by
    simp only [add_zero, mul_zero] at hd
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with h hh hend
    simp only [zero_add, add_zero, mul_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt (mem_Ioi.mp hh)))
      (sub_nonneg.mpr (compare_at_one hc hx hxy hh hend.le))
  simpa only [zero_mul] using ((le_div_iff₀ (sq_pos_of_pos (add_pos (F_pos hx) (F_pos hy)))).mp hl)

theorem feasible_strong {c : ℝ} (hc : Feasible c) : Strong c := by
  intro a b h ha hab hh he
  have hb := ha.trans hab
  have hu := add_pos ha hh
  have hv := hu.trans_le he
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ ht => (ratio_deriv ha hb hu hv ht).continuousAt.continuousWithinAt
  intro t ht
  have ht' : 0 < t := interior_subset ht
  have hq := mul_le_mul_of_nonneg_right he ht'.le
  rw [add_mul, add_mul, mul_assoc c] at hq
  have hl := segment_strict hc (mul_pos ha ht') (mul_lt_mul_of_pos_right hab ht')
    (mul_pos hh ht') hq
  rw [(ratio_deriv ha hb hu hv ht').deriv, add_mul a, add_mul b, mul_assoc c]
  exact mul_pos (div_pos (div_pos (density_pos ha hb ht') (density_pos hu hv ht')) ht')
    (sub_pos.mpr hl)

theorem strong_good {c : ℝ} (hc : Strong c) : Good c :=
  fun a b h ha hab hh he => (hc a b h ha hab hh he).monotoneOn

#print axioms Good
#print axioms Strong
#print axioms good_feasible
#print axioms feasible_strong
#print axioms strong_good
end CriticalDirection
