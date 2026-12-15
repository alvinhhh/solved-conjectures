import GapLimit

/-! An interval of genuine accumulation points, and the three counterexamples. -/
namespace CubicGaps

noncomputable section
open Filter Topology

theorem interval_closure {y : ℝ} (lo : 38 < y) (hi : y < 41) :
    y ∈ closure (delta cubic) := by
  have hp : ∀ r : ℝ, 0 ≤ r → scale r ^ 3 = 1 + r^3 := fun r hr => by
    simpa only [scale, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := 1 + r^3) (by positivity) (show (3 : ℕ) ≠ 0 by decide)
  have hc : ContinuousOn curve (Set.Icc 0 (1/2)) := by
    have hs : Continuous scale :=
      (Real.continuous_rpow_const (q := (3 : ℝ)⁻¹) (by positivity)).comp
        (continuous_const.add (continuous_id.pow 3))
    exact (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).continuousOn.div
      (hs.pow 2).continuousOn (fun _ hr => pow_ne_zero _ (scale_pos hr.1).ne')
  have hz : curve 0 = 41 := by norm_num [curve,scale]
  have hu : curve (1/2) < 38 := by
    have hs := scale_pos (r := 1/2) (by norm_num)
    have ha : (26:ℝ)/25 < scale (1/2) :=
      lt_of_pow_lt_pow_left₀ 3 hs.le (by rw [hp _ (by norm_num)]; norm_num)
    unfold curve
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pow_lt_pow_left₀ ha (by norm_num) (show (2:ℕ) ≠ 0 by decide)]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num) hc
    (show y ∈ Set.Icc (curve (1/2)) (curve 0) from ⟨by linarith,by linarith⟩)
  rw [← he]
  apply isClosed_closure.mem_of_tendsto (gap_limit hr.1)
  filter_upwards [eventually_ge_atTop 8] with k hk
  apply subset_closure
  refine adjacent k (height r k) hk ?_
  have hh : (height r k : ℝ) ≤ r*k := Nat.floor_le (mul_nonneg hr.1 (by positivity))
  have := mul_le_mul_of_nonneg_right hr.2 (Nat.cast_nonneg (α:=ℝ) k)
  exact_mod_cast (show 2*(height r k:ℝ) ≤ k by linarith)

theorem interval_accumulation (y : ℝ) (lo : 38 < y) (hi : y < 41) :
    AccPt y (𝓟 (delta cubic)) := by
  rw [accPt_iff_frequently]
  intro h
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp h
  let a := min (ε/3) ((41-y)/2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have h₁ : a ≤ ε/3 := min_le_left _ _
  have h₂ : a ≤ (41-y)/2 := min_le_right _ _
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp
    (interval_closure (y := y+a) (by linarith) (by linarith)) a ha
  rw [Real.dist_eq, abs_lt] at hd
  have hb : x ∈ Metric.ball y ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact hball hb ⟨ne_of_gt (by linarith),hx⟩

theorem answers :
    AccPt (79/2:ℝ) (𝓟 (delta cubic)) ∧
    (∀ z : ℤ, (79/2:ℝ) ≠ z) ∧
    (79/2:ℝ) ∉ delta maximum ∧
    AccPt (39:ℝ) (𝓟 (delta cubic)) ∧ (39:ℝ) ∈ delta cubic := by
  have hn : ∀ z : ℤ, (79/2:ℝ) ≠ z := by
    intro z h
    have h₁ : (39 : ℤ) < z := by exact_mod_cast (show (39:ℝ) < z by linarith)
    have h₂ : z < (40 : ℤ) := by exact_mod_cast (show (z:ℝ) < 40 by linarith)
    omega
  refine ⟨interval_accumulation _ (by norm_num) (by norm_num), hn, ?_,
    interval_accumulation _ (by norm_num) (by norm_num), integer_gap⟩
  rintro ⟨a,b,c,d,_,_,he,_⟩
  apply hn (((max c d : ℕ) : ℤ) - ((max a b : ℕ) : ℤ))
  simpa only [Int.cast_sub,Int.cast_natCast,maximum] using he

end
end CubicGaps
