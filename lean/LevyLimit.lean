import LevyBalance
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace LevyWeights

open Set Filter Real
open scoped Topology

variable {p n h : ℝ → ℝ}

theorem Shape.diff (H : Shape p n) : ConcaveOn ℝ (Ici 0) (p-n) := by
  rw [sub_eq_add_neg]
  exact H.positive.add H.negative.neg

/-- A slope taken from the origin is nonincreasing. -/
theorem slope_anti (hh : ConcaveOn ℝ (Ici 0) h) (hz : h 0 = 0)
    {x y : ℝ} (hx : 0 < x) (hle : x ≤ y) :
    h y / y ≤ h x / x := by
  have hy := hx.trans_le hle
  have r := hh.neg.secant_mono (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici)
    (mem_Ici.mpr hx.le) (mem_Ici.mpr hy.le) hx.ne' hy.ne' hle
  simpa only [Pi.neg_apply,hz,neg_zero,sub_zero,neg_div,neg_le_neg_iff] using r

theorem slope_exists (hh : ConcaveOn ℝ (Ici 0) h) (hz : h 0 = 0)
    (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun x => h x / x) atTop (𝓝 c) := by
  let g := fun x : ℝ => h (max x 1) / max x 1
  have hpos (x : ℝ) : 0 < max x 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hg : Antitone g := fun x y hxy => slope_anti hh hz (hpos x) (max_le_max hxy le_rfl)
  have lo (x : ℝ) : 0 ≤ g x := div_nonneg (hn _ (hpos x).le) (hpos x).le
  refine ⟨⨅ x, g x, le_ciInf lo, ?_⟩
  have hlim := tendsto_atTop_ciInf hg (show BddBelow (range g) from
    ⟨0,by rintro _ ⟨x,rfl⟩; exact lo x⟩)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp only [g,max_eq_left hx]

/-- Both finite slopes at infinity follow from the three shape tests. -/
theorem Shape.slopes (H : Shape p n) :
    ∃ cp cn : ℝ, 0 ≤ cn ∧ cn ≤ cp ∧
      Tendsto (fun x => p x / x) atTop (𝓝 cp) ∧
      Tendsto (fun x => n x / x) atTop (𝓝 cn) := by
  obtain ⟨cp,_,hp⟩ := slope_exists H.positive H.p_zero
    (fun x hx => (H.n_nn x hx).trans (H.order x hx))
  obtain ⟨d,hd,hl⟩ := slope_exists H.diff (by simp [H.p_zero,H.n_zero])
    (fun x hx => sub_nonneg.mpr (H.order x hx))
  have hn : Tendsto (fun x => n x / x) atTop (𝓝 (cp-d)) := by
    apply (hp.sub hl).congr
    intro x
    simp only [Pi.sub_apply,sub_div, sub_sub_cancel]
  refine ⟨cp,cp-d,?_,sub_le_self _ hd,hp,hn⟩
  apply ge_of_tendsto hn
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact div_nonneg (H.n_nn x hx) hx

/-- Tail order at arbitrarily large arguments implies tail order everywhere. -/
theorem tail_order (hp : ConcaveOn ℝ (Ici 0) p) (hn : ConvexOn ℝ (Ici 0) n)
    (hp0 : p 0 = 0) (hn0 : n 0 = 0)
    (ht : ∀ r : ℝ, 0 < r → ∃ u : ℝ, r ≤ u ∧ n u ≤ p u)
    (x : ℝ) (hx : 0 ≤ x) : n x ≤ p x := by
  rcases hx.eq_or_lt with e|h
  · rw [← e,hp0,hn0]
  obtain ⟨y,hy,k⟩ := ht x h
  have hi := slope_anti (hp.add hn.neg) (by simp [hp0,hn0]) h hy
  have pos : 0 ≤ (p + -n) y / y :=
    div_nonneg (by simp only [Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg]; exact sub_nonneg.mpr k)
      (h.le.trans hy)
  have aux := (le_div_iff₀ h).mp (pos.trans hi)
  rw [zero_mul] at aux
  simpa only [Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg,sub_nonneg] using aux

end LevyWeights

#print axioms LevyWeights.Shape.diff
#print axioms LevyWeights.slope_anti
#print axioms LevyWeights.slope_exists
#print axioms LevyWeights.Shape.slopes
#print axioms LevyWeights.tail_order
