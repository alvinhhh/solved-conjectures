import HungAdmissible
import HungBridge
import HungJacobian
import HungNegative
import HungReflect
import HungShapes

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Set HungProfile HungBridge

/-- Match the Pearson coefficient of two adjacent order statistics from the
same product sample to the finite moment calculation. -/
theorem rho_eq_corr {d : ℕ} (p : Fin d → ℝ × ℕ) (hc : Continuous (quant p))
    (hs : StrictMonoOn (quant p) (Icc 0 1)) {i n : ℕ} (hi : 1 ≤ i) (hn : i < n) :
    rho (Measure.map (quant p) unitLaw) n i = corr p i n := by
  have first (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ n) :
      (∫ x, rankVal x j ∂sample (Measure.map (quant p) unitLaw) n) =
        betaMean (quant p) j n :=
    marginal_law hj hk hc hs (f := id) continuous_id
  have second (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ n) :
      (∫ x, rankVal x j ^ 2 ∂sample (Measure.map (quant p) unitLaw) n) =
        betaMean (fun t => quant p t ^ 2) j n :=
    marginal_law hj hk hc hs (f := fun t => t ^ 2) (continuous_id.pow 2)
  have joint :
      (∫ x, rankVal x i * rankVal x (i+1) ∂sample (Measure.map (quant p) unitLaw) n) =
        triangleMean (fun u t => quant p u * quant p t) i n :=
    adjacent_law hi hn hc hs (f := fun u t => u * t) (continuous_fst.mul continuous_snd)
  rw [corr_eq_integral]
  unfold rho
  dsimp only
  rw [first i hi hn.le, first (i+1) (Nat.succ_pos i) hn, second i hi hn.le,
    second (i+1) (Nat.succ_pos i) hn, joint]

def DecreasingLaw (μ : Measure ℝ) : Prop :=
  ∃ h : ℝ → ℝ, Law μ h 0 1 ∧ StrictAntiOn h (Ioo 0 1)

def IncreasingLaw (μ : Measure ℝ) : Prop :=
  ∃ h : ℝ → ℝ, Law μ h (-1) 0 ∧ StrictMonoOn h (Ioo (-1) 0)

def SymmetricLaw (μ : Measure ℝ) : Prop :=
  ∃ h : ℝ → ℝ, Law μ h 0 44 ∧ (∀ y, h (44-y) = h y) ∧
    StrictMonoOn h (Ioc 0 22) ∧ StrictAntiOn h (Ico 22 44)

def down (r : ℕ) := Measure.map (quant (power r)) unitLaw
def up (r : ℕ) := Measure.map (fun t => -quant (power r) t) unitLaw
def symmetric := Measure.map (quant cubic) unitLaw

theorem power_laws {r : ℕ} (hr : 2 ≤ r) :
    DecreasingLaw (down r) ∧ IncreasingLaw (up r) := by
  have hc := power_quant_continuous r
  obtain ⟨h,hm,hn,hz,hh,he⟩ := quantile_density (power_strict (r := r) (by omega)) hc
    (fun x _ => power_hasDerivAt r x) (powerD_pos hr) (powerD_continuous r)
  rw [power_quant_zero hr, power_quant_one] at hz
  obtain ⟨hp,ha⟩ := power_density_shape hr hh
  obtain ⟨g,gm,gn,gz,gp,ga,ge⟩ := negative_density hc hm hn hz hp ha he
  exact ⟨⟨h, ⟨admissible hc he, hm, hn, hz, hp, he⟩, ha⟩,
    ⟨g, ⟨admissible hc.neg ge, gm, gn, gz, gp, ge⟩, ga⟩⟩

theorem symmetric_law : SymmetricLaw symmetric := by
  obtain ⟨h,hm,hn,hz,hh,he⟩ := quantile_density (cubic_strict.strictMonoOn _) cubic_quant_continuous
    (fun x _ => cubic_hasDerivAt x) (fun x _ => cubicD_pos x) cubicD_continuous
  rw [cubic_quant_zero, cubic_quant_one] at hz
  obtain ⟨hp,hs,hl,hr⟩ := cubic_density_shape hh hz
  exact ⟨h, ⟨admissible cubic_quant_continuous he, hm, hn, hz, hp, he⟩, hs, hl, hr⟩

theorem down_corr (r n i : ℕ) (hr : 0 < r) (hi : 1 ≤ i) (hn : i < n) :
    rho (down r) n i = corr (power r) i n :=
  rho_eq_corr _ (power_quant_continuous r) (power_strict hr) hi hn

theorem up_corr (r n i : ℕ) (hr : 0 < r) (hi : 1 ≤ i) (hn : i < n) :
    rho (up r) n i = corr (power r) (n-i) n :=
  (rho_reflect n i hi hn (power_quant_continuous r) (power_strict hr)).trans
    (down_corr r n (n-i) hr (by omega) (by omega))

/-- Both directions in the two-position clause fail at sample size three. -/
theorem two_positions :
    DecreasingLaw (down 2) ∧ IncreasingLaw (up 2) ∧
    rho (down 2) 3 1 < rho (down 2) 3 2 ∧ rho (up 2) 3 2 < rho (up 2) 3 1 := by
  obtain ⟨hd,hu⟩ := power_laws (r := 2) (by decide)
  refine ⟨hd,hu,?_,?_⟩
  · rw [down_corr 2 3 1 (by decide) (by decide) (by decide),
      down_corr 2 3 2 (by decide) (by decide) (by decide)]
    exact endpoint_reversal
  · rw [up_corr 2 3 2 (by decide) (by decide) (by decide),
      up_corr 2 3 1 (by decide) (by decide) (by decide)]
    exact endpoint_reversal

/-- For both monotonicity directions the unique maximum is at the opposite
end from the proposed fall or rise, with the middle rank strictly worse. -/
theorem three_positions :
    DecreasingLaw (down 11) ∧ IncreasingLaw (up 11) ∧
    (rho (down 11) 4 1 < rho (down 11) 4 2 ∧ rho (down 11) 4 2 < rho (down 11) 4 3) ∧
    (rho (up 11) 4 3 < rho (up 11) 4 2 ∧ rho (up 11) 4 2 < rho (up 11) 4 1) := by
  obtain ⟨hd,hu⟩ := power_laws (r := 11) (by decide)
  refine ⟨hd,hu,?_,?_⟩
  · rw [down_corr 11 4 1 (by decide) (by decide) (by decide),
      down_corr 11 4 2 (by decide) (by decide) (by decide),
      down_corr 11 4 3 (by decide) (by decide) (by decide)]
    exact offcenter_maximum
  · rw [up_corr 11 4 1 (by decide) (by decide) (by decide),
      up_corr 11 4 2 (by decide) (by decide) (by decide),
      up_corr 11 4 3 (by decide) (by decide) (by decide)]
    exact offcenter_maximum

/-- The same symmetric density with a central mode violates the central
maximum and midpoint concavity conjectures for Pearson correlation. -/
theorem central_minimum :
    SymmetricLaw symmetric ∧ rho symmetric 4 2 < rho symmetric 4 1 ∧
    rho symmetric 4 2 < rho symmetric 4 3 ∧
    2 * rho symmetric 4 2 < rho symmetric 4 1 + rho symmetric 4 3 := by
  refine ⟨symmetric_law, ?_⟩
  have h (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 4) : rho symmetric 4 i = corr cubic i 4 :=
    rho_eq_corr _ cubic_quant_continuous (cubic_strict.strictMonoOn _) h₁ h₂
  rw [h 1 (by decide) (by decide), h 2 (by decide) (by decide), h 3 (by decide) (by decide)]
  exact symmetric_valley

/-- At lag one the monotone-density assertion fails in both directions,
including its two-position clause. A single symmetric law contradicts both
the proposed central maximum and the midpoint inequality. -/
theorem counterexamples :
    (∃ μ ν : Measure ℝ, DecreasingLaw μ ∧ IncreasingLaw ν ∧
      rho μ 3 1 < rho μ 3 2 ∧ rho ν 3 2 < rho ν 3 1) ∧
    (∃ μ ν : Measure ℝ, DecreasingLaw μ ∧ IncreasingLaw ν ∧
      (rho μ 4 1 < rho μ 4 2 ∧ rho μ 4 2 < rho μ 4 3) ∧
      (rho ν 4 3 < rho ν 4 2 ∧ rho ν 4 2 < rho ν 4 1)) ∧
    (∃ μ : Measure ℝ, SymmetricLaw μ ∧
      rho μ 4 2 < rho μ 4 1 ∧ rho μ 4 2 < rho μ 4 3 ∧
      2 * rho μ 4 2 < rho μ 4 1 + rho μ 4 3) :=
  ⟨⟨down 2, up 2, two_positions⟩, ⟨down 11, up 11, three_positions⟩,
    ⟨symmetric, central_minimum⟩⟩

end HungSample
