import SingletonGrowth
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

open Filter Topology
open scoped ENNReal

/-- Every reduced polymatroid on a ground type of size n contributes all its
singleton ratios. The supremum is taken in the extended nonnegative reals. -/
def ratios (n : ℕ) : Set ℝ≥0∞ :=
  {r | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Fintype.card ι = n ∧
    ∃ (f : Finset ι → ℝ) (a b : ι), Poly f ∧ Reduced f a ∧ 0 < f {a} ∧
      r = ENNReal.ofReal (f {b} / f {a})}

def maxRatio (n : ℕ) : ℝ≥0∞ := sSup (ratios n)

theorem ratio_bound {n : ℕ} {r : ℝ} (h : Witness n r) :
    ENNReal.ofReal r ≤ maxRatio n := by
  obtain ⟨ι, inst, dec, hc, f, a, b, _, hp, _, hr, ha, hb⟩ := h
  exact (ENNReal.ofReal_le_ofReal hb).trans
    (le_sSup (s := ratios n) ⟨ι, inst, dec, hc, f, a, b, hp, hr, by rw [ha]; exact one_pos, rfl⟩)

theorem root_limit :
    Tendsto (fun n : ℕ => maxRatio n ^ (((n-1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top_iff_nat.mpr
  intro k
  obtain ⟨m, hm⟩ := exists_nat_gt (16*((↑(k+1 : ℕ) : ℝ)^8))
  filter_upwards [eventually_ge_atTop (m+32)] with n hn
  have hl : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hb : (1 : ℝ) ≤ ↑(k+1 : ℕ) := by simp
  have hw := beats_base hb (show 32 ≤ n by omega) (hm.le.trans hl)
  have hp := ratio_bound (weaken hw (pow_le_pow_right₀ hb (Nat.sub_le n 1)))
  have hh : (↑(k+1 : ℕ) : ℝ≥0∞)^(n-1) ≤ maxRatio n := by
    simpa only [← Nat.cast_pow, ENNReal.ofReal_natCast] using hp
  have he := ENNReal.rpow_le_rpow hh (show 0 ≤ (((n-1 : ℕ) : ℝ)⁻¹) by positivity)
  rw [ENNReal.pow_rpow_inv_natCast (by omega)] at he
  exact lt_of_lt_of_le (by exact_mod_cast (Nat.lt_succ_self k)) he

/-- The normalized logarithm tends to positive infinity. -/
theorem log_limit :
    Tendsto (fun n : ℕ => (↑(((n-1 : ℕ) : ℝ)⁻¹) : EReal) * ENNReal.log (maxRatio n))
      atTop (𝓝 ⊤) := by
  simpa only [Function.comp_def, ENNReal.log_rpow, ENNReal.log_top] using
    (ENNReal.continuous_log.tendsto ⊤).comp root_limit

#print axioms ratios
#print axioms maxRatio
#print axioms ratio_bound
#print axioms root_limit
#print axioms log_limit
end SingletonRatio
