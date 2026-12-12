import ElephantSeries

open MeasureTheory Real Set Filter
noncomputable section
namespace Elephant.Inversion

variable {b c r d : ℝ} {k h : ℝ → ℝ}

/-- The density of the non-atomic part of the normalized inverse. -/
def inverseTail (c : ℝ) (k : ℝ → ℝ) := series (fun t => (-1/c) * k t)

/-- Normalize the reciprocal transform and bound the density of its non-atomic part in the weighted norm. -/
theorem reciprocal (hk : Weighted b k) (hsmall : wnorm b k < c) :
    Weighted b (inverseTail c k) ∧
    wnorm b (inverseTail c k) ≤ wnorm b k / (c - wnorm b k) ∧
    ∀ s, -s ≤ b → 0 < c + lap k s ∧
      1 / (c + lap k s) = (1/c) * (1 + lap (inverseTail c k) s) := by
  have hc := (wnorm_nonneg b k).trans_lt hsmall
  have hq : wnorm b (fun t => (-1/c)*k t) = wnorm b k / c := by
    rw [wnorm_scale, abs_div, abs_neg, abs_one, abs_of_pos hc]
    ring
  have hlt : wnorm b k / c < 1 := (div_lt_one hc).mpr hsmall
  obtain ⟨hw, hn, ht⟩ := (hk.scale (-1/c)).geometric (hq.trans_lt hlt)
  refine ⟨hw, hn.trans ?_, ?_⟩
  · rw [hq, show 1 - wnorm b k / c = (c-wnorm b k)/c by field_simp]
    exact le_of_eq (div_div_div_cancel_right₀ hc.ne' _ _)
  intro s hs
  have hp : 0 < c + lap k s := by linarith [(abs_le.mp (hk.lap_bound hs)).1]
  refine ⟨hp, ?_⟩
  rw [inverseTail, ht s hs, lap_scale,
    show 1 - (-1/c)*lap k s = (c+lap k s)/c by field_simp; ring]
  field_simp
  ring

/-- The IVT argument for a general interval containing r. -/
theorem slow_root {x y m : ℝ} (hh : Weighted b h) (hy : y ≤ b)
    (hm : 0 < m) (hc : m ≤ c - wnorm b h) (hx : x < r) (hr : r < y)
    (hdx : |d| < (r-x)*m) (hdy : |d| < (y-r)*m) :
    ∃ l ∈ Ioo x y, (r-l)*(c+lap h (-l))+d = 0 ∧ |l-r| ≤ |d|/m := by
  let F := fun l => (r-l)*(c+lap h (-l))+d
  have hb (l : ℝ) (hl : l ≤ y) : m ≤ c + lap h (-l) := by
    have ha := hh.lap_bound (s := -l) (by simpa using hl.trans hy)
    linarith [(abs_le.mp ha).1]
  have hcont : ContinuousOn (fun l => lap h (-l)) (Icc x y) :=
    hh.continuous_lap.comp (continuous_neg.continuousOn)
      (fun _ hl => neg_le_neg (hl.2.trans hy))
  have hF : ContinuousOn F (Icc x y) :=
    ((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_const.add hcont)).add continuousOn_const
  have h0 : (0 : ℝ) ∈ Ioo (F y) (F x) := by
    constructor
    · dsimp [F]
      linarith [mul_le_mul_of_nonneg_left (hb y le_rfl) (sub_nonneg.mpr hr.le),
        le_abs_self d]
    · dsimp [F]
      linarith [mul_le_mul_of_nonneg_left (hb x (hx.trans hr).le) (sub_nonneg.mpr hx.le),
        neg_le_abs d]
  obtain ⟨l, hl, he⟩ := intermediate_value_Ioo' (hx.trans hr).le hF h0
  refine ⟨l, hl, he, (le_div_iff₀ hm).mpr ?_⟩
  have ht := hb l hl.2.le
  have heq : (l-r)*(c+lap h (-l)) = d := by dsimp [F] at he; linarith
  calc
    _ ≤ |l-r| * (c+lap h (-l)) := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    _ = |d| := by rw [← heq, abs_mul, abs_of_pos (hm.trans_le ht)]

theorem choose_root (hc : 3/4 ≤ c) (hr : |r-1| ≤ 1/8) (hd : |d| < 1/16)
    (hh : Weighted (3/2) h) (hs : wnorm (3/2) h < 1/16) :
    ∃ l ∈ Ioo (3/4 : ℝ) (5/4), (r-l)*(c+lap h (-l))+d = 0 ∧ |l-r| ≤ 2*|d| := by
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  rw [show 2 * |d| = |d| / (1/2) by ring]
  exact slow_root hh (by norm_num) (by norm_num) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

/-- This estimate is independent of the IVT selection. -/
theorem root_close {l : ℝ} (hc : 3/4 ≤ c) (hh : Weighted (3/2) h)
    (hs : wnorm (3/2) h < 1/16) (hl : l ≤ 3/2)
    (he : (r-l)*(c+lap h (-l))+d = 0) : |l-r| ≤ 2*|d| := by
  have hb := hh.lap_bound (s := -l) (by simpa using hl)
  have hm : 1/2 ≤ c+lap h (-l) := by linarith [(abs_le.mp hb).1]
  have heq : (l-r)*(c+lap h (-l)) = d := by linarith
  have ht : |l-r| * (c+lap h (-l)) = |d| := by
    rw [← heq, abs_mul, abs_of_pos (by linarith : 0 < c+lap h (-l))]
  linarith [mul_le_mul_of_nonneg_left hm (abs_nonneg (l-r))]

end Elephant.Inversion
