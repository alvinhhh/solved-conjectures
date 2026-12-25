import StableLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StableModes

open Set Filter Real
open scoped Topology

/-- Strict increase, strict decrease, strict increase, with two genuine turns. -/
def TwoTurns (g : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ StrictMonoOn g (Iic a) ∧ StrictAntiOn g (Icc a b) ∧
    StrictMonoOn g (Ici b)

def OnePeak (g : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, StrictMonoOn g (Iic a) ∧ StrictAntiOn g (Ici a)

private theorem slope_le {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    {x y : ℝ} (xy : x < y) (h : ∀ z ∈ Ioo x y, 0 ≤ d z) : g x ≤ g y := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope g d xy
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have a := h z hz
  rw [e, le_div_iff₀ (sub_pos.mpr xy), zero_mul] at a
  exact sub_nonneg.mp a

private theorem rise {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    (ha : AnalyticOnNhd ℝ g univ) (hn : ∃ t, d t ≠ 0)
    {x y : ℝ} (xy : x < y) (h : ∀ z ∈ Ioo x y, 0 ≤ d z) : g x < g y := by
  apply (slope_le hd xy h).lt_of_ne
  intro same
  obtain ⟨z,xz,zy⟩ := exists_between xy
  have heq : g =ᶠ[𝓝 z] (fun _ => g x) := by
    filter_upwards [Ioo_mem_nhds xz zy] with t ht
    have a := slope_le hd ht.1 (fun u hu => h u ⟨hu.1,hu.2.trans ht.2⟩)
    have b := slope_le hd ht.2 (fun u hu => h u ⟨ht.1.trans hu.1,hu.2⟩)
    exact le_antisymm (b.trans same.ge) a
  have gl := ha.eq_of_eventuallyEq analyticOnNhd_const heq
  obtain ⟨t,ht⟩ := hn
  have de := hd t
  rw [gl] at de
  exact ht (de.unique (hasDerivAt_const _ _))

private theorem fall {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    (ha : AnalyticOnNhd ℝ g univ) (hn : ∃ t, d t ≠ 0)
    {x y : ℝ} (xy : x < y) (h : ∀ z ∈ Ioo x y, d z ≤ 0) : g y < g x := by
  obtain ⟨t,ht⟩ := hn
  exact neg_lt_neg_iff.mp (rise (fun x => (hd x).neg) ha.neg ⟨t,neg_ne_zero.mpr ht⟩ xy
    (fun z hz => neg_nonneg.mpr (h z hz)))

theorem two_turns {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    (ha : AnalyticOnNhd ℝ g univ) (hs : NoMinusPlusMinus d)
    {l t r : ℝ} (lt : l < t) (tr : t < r)
    (lp : 0 < d l) (tm : d t < 0) (rp : 0 < d r) : TwoTurns g := by
  let S := {x | d x < 0}
  have ne : S.Nonempty := ⟨t,tm⟩
  have lo : BddBelow S := ⟨l, fun x hx => le_of_not_gt fun h => tm.not_ge (hs h lt hx lp)⟩
  have hi : BddAbove S := ⟨r, fun x hx => le_of_not_gt fun h => (show d x < 0 from hx).not_ge
    (hs tr h tm rp)⟩
  have hn : ∃ z, d z ≠ 0 := ⟨t,tm.ne⟩
  have ab : sInf S < sSup S := by
    by_contra! e
    have a : sInf S ≤ t := csInf_le lo tm
    have b : t ≤ sSup S := le_csSup hi tm
    have hgun : ∀ z ∈ Iio t, 0 ≤ d z := by
      intro z hz
      exact le_of_not_gt fun h => (show z < t from hz).not_ge
        (b.trans (e.trans (csInf_le lo h)))
    have he : ∀ᶠ w in 𝓝[<] (0 : ℝ), w⁻¹ • (g (t+w)-g t) < 0 :=
      (hd t).tendsto_slope_zero_left.eventually (gt_mem_nhds tm)
    obtain ⟨w,hw,hw'⟩ := (he.and self_mem_nhdsWithin).exists
    have wn : w < 0 := hw'
    have hle := slope_le hd (show t+w < t from add_lt_of_neg_right t wn)
      (fun z hz => hgun z hz.2)
    exact hw.not_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr wn.le) (sub_nonpos.mpr hle))
  refine ⟨sInf S,sSup S,ab,?_,?_,?_⟩
  · intro x _ y hy xy
    apply rise hd ha hn xy
    intro z hz
    exact le_of_not_gt fun h => (hz.2.trans_le hy).not_ge (csInf_le lo h)
  · intro x hx y hy xy
    apply fall hd ha hn xy
    intro z hz
    obtain ⟨u,hu,uz⟩ := exists_lt_of_csInf_lt ne (hx.1.trans_lt hz.1)
    obtain ⟨v,hv,zv⟩ := exists_lt_of_lt_csSup ne (hz.2.trans_le hy.2)
    exact le_of_not_gt fun h => (show d v < 0 from hv).not_ge (hs uz zv hu h)
  · intro x hx y _ xy
    apply rise hd ha hn xy
    intro z hz
    exact le_of_not_gt fun h => (lt_of_le_of_lt hx hz.1).not_ge (le_csSup hi h)

/-- When a negative derivative occurs and arbitrarily late negative derivatives
are available, the last two pieces merge into one decreasing piece. -/
theorem one_peak {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    (ha : AnalyticOnNhd ℝ g univ) (hs : NoMinusPlusMinus d)
    {l t : ℝ} (lt : l < t) (lp : 0 < d l) (tm : d t < 0)
    (hr : ∀ x, ∃ z > x, d z < 0) : OnePeak g := by
  let S := {x | d x < 0}
  have ne : S.Nonempty := ⟨t,tm⟩
  have lo : BddBelow S := ⟨l, fun x hx => le_of_not_gt fun h => tm.not_ge (hs h lt hx lp)⟩
  have hn : ∃ z, d z ≠ 0 := ⟨t,tm.ne⟩
  refine ⟨sInf S,?_,?_⟩
  · intro x _ y hy xy
    apply rise hd ha hn xy
    intro z hz
    exact le_of_not_gt fun h => (hz.2.trans_le hy).not_ge (csInf_le lo h)
  · intro x hx y _ xy
    apply fall hd ha hn xy
    intro z hz
    obtain ⟨u,hu,uz⟩ := exists_lt_of_csInf_lt ne (lt_of_le_of_lt hx hz.1)
    obtain ⟨v,zv,hv⟩ := hr z
    exact le_of_not_gt fun h => hv.not_ge (hs uz zv hu h)

theorem increasing {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    (ha : AnalyticOnNhd ℝ g univ) (hn : ∃ t, d t ≠ 0) (h : ∀ x, 0 ≤ d x) :
    StrictMono g := fun _ _ xy => rise hd ha hn xy (fun z _ => h z)


end StableModes

#print axioms StableModes.TwoTurns
#print axioms StableModes.OnePeak
#print axioms StableModes.two_turns
#print axioms StableModes.one_peak
#print axioms StableModes.increasing
