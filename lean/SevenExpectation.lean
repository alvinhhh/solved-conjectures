import SevenSeries

/-! Minimizing the extended expectation over every iid law on the omitted triples. -/
namespace SevenCoupons
noncomputable section
open Finset
open scoped ENNReal

def expectation (p : Law) : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (uncovered p n univ)

theorem clock_expectation (p : Law) (R : Value) (h : Clock p R) :
    expectation p = ENNReal.ofReal (R univ) := by
  have hs := clock_hasSum p R h
  rw [expectation,← ENNReal.ofReal_tsum_of_nonneg (fun n => uncovered_nonneg p h.valid n univ)
    hs.summable,hs.tsum_eq]

theorem infinite_expectation (p : Law) (hp : Distribution p) (h : ¬ProperLaw p) :
    expectation p = ∞ := by
  unfold ProperLaw at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hm : 1 ≤ missed p i := sub_nonpos.mp (le_of_not_gt hi)
  apply top_unique
  calc
    ∞ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ expectation p := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_pow₀ hm).trans (missed_lower p hp i n _ (mem_univ i)))

theorem block_expectation (x : Triple) (a : ℝ) (ha : 0 < a) (hu : a < 1) :
    Distribution (blockLaw x a) ∧ expectation (blockLaw x a) = ENNReal.ofReal (meanAt a) := by
  obtain ⟨R,h,he⟩ := family_clock x a ha hu
  exact ⟨h.valid,(clock_expectation _ R h).trans (congrArg ENNReal.ofReal he)⟩

theorem unrestricted_mean (a : ℝ) (ha : OptimalMass a) (p : Law) (hp : Distribution p) :
    ENNReal.ofReal (meanAt a) ≤ expectation p ∧
    (expectation p = ENNReal.ofReal (meanAt a) ↔ ∃ x : Triple, p = blockLaw x a) := by
  by_cases h : ProperLaw p
  · have hc := built_clock p hp h
    have hl := minimum_bound a ha p _ hp hc.empty (fun s => (hc.recurs s).ge)
    rw [clock_expectation _ _ hc]
    refine ⟨ENNReal.ofReal_le_ofReal hl,?_⟩
    rw [← minimum_iff a ha p _ hc]
    obtain ⟨R,hr,he⟩ := family_clock sampleTriple a ha.1 ha.2.1
    have hn : 0 ≤ meanAt a := (clock_nonneg _ R hr univ).trans_eq he
    exact ⟨fun h' => by
      have hh := congrArg ENNReal.toReal h'
      rwa [ENNReal.toReal_ofReal (clock_nonneg _ _ hc univ),ENNReal.toReal_ofReal hn] at hh,
      congrArg ENNReal.ofReal⟩
  · rw [infinite_expectation p hp h]
    refine ⟨le_top,fun he => (ENNReal.ofReal_ne_top he.symm).elim,?_⟩
    rintro ⟨x,rfl⟩
    exact (h (block_proper x a ha.1 ha.2.1)).elim

theorem minimum_expectation :
    ∃! a : ℝ, OptimalMass a ∧
      (∀ x : Triple, Distribution (blockLaw x a) ∧
        expectation (blockLaw x a) = ENNReal.ofReal (meanAt a)) ∧
      ∀ p : Law, Distribution p →
        ENNReal.ofReal (meanAt a) ≤ expectation p ∧
        (expectation p = ENNReal.ofReal (meanAt a) ↔ ∃ x : Triple, p = blockLaw x a) := by
  obtain ⟨a,ha,hu⟩ := one_mass
  exact ⟨a,⟨ha,fun x => block_expectation x a ha.1 ha.2.1,
    unrestricted_mean a ha⟩,fun b hb => hu b hb.1⟩

end
end SevenCoupons
