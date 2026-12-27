import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Counterexamples to the proposed replacement in Bardenet and Maillard,
Bernoulli 21 (2015), Remark 4.2. Every subset of n labels has equal weight.
The sample standard deviation uses the divisor n, as in their equation (26).
-/

noncomputable section
open Finset

namespace SamplingDeficit

def mean {N : ℕ} (v : Fin N → ℝ) (s : Finset (Fin N)) : ℝ :=
  (∑ i ∈ s, v i) / (s.card : ℝ)

def variance {N : ℕ} (v : Fin N → ℝ) (s : Finset (Fin N)) : ℝ :=
  (∑ i ∈ s, (v i - mean v s)^2) / (s.card : ℝ)

def sd {N : ℕ} (v : Fin N → ℝ) (s : Finset (Fin N)) : ℝ :=
  Real.sqrt (variance v s)

def rho (N n : ℕ) : ℝ :=
  if 2*n ≤ N then 1 - ((n : ℝ) - 1) / N
  else (1 - (n : ℝ) / N) * (1 + 1 / (n : ℝ))

def radius (N n : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (4 * rho N n) * Real.sqrt (Real.log (3/δ) / (2*(n : ℝ)))

def failure {N : ℕ} (v : Fin N → ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  let draws := powersetCard n (univ : Finset (Fin N))
  ((draws.filter (fun s => sd v s + radius N n δ ≤ sd v univ)).card : ℝ) /
    (draws.card : ℝ)

def spike (n : ℕ) (i : Fin (n+1)) : ℝ := if i = 0 then 1 else 0

def confidence (n : ℕ) : ℝ := 15 / (16*((n : ℝ)+1))

private theorem log32 : Real.log 32 < 7/2 := by
  have he : (27/10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_lt_pow_left₀ he (by norm_num) (show (7 : ℕ) ≠ 0 by decide)
  have h7 : Real.log ((32 : ℝ)^2) < (7 : ℕ) * (1 : ℝ) := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    rw [Real.exp_nat_mul]
    exact lt_trans (by norm_num : (32 : ℝ)^2 < (27/10 : ℝ)^7) hp
  rw [Real.log_pow] at h7
  norm_num at h7
  linarith

theorem spike_variance (n : ℕ) :
    variance (spike n) univ = (n : ℝ) / ((n : ℝ)+1)^2 := by
  have em : mean (spike n) univ = 1 / ((n : ℝ)+1) := by
    simp [mean, spike]
  let m := 1 / ((n : ℝ)+1)
  have erase : (∑ i ∈ (univ : Finset (Fin (n+1))).erase 0, (spike n i-m)^2) =
      (n : ℝ)*(0-m)^2 := by
    calc
      _ = ∑ _i ∈ (univ : Finset (Fin (n+1))).erase 0, (0-m)^2 := by
        refine sum_congr rfl ?_
        intro i hi
        rw [spike, ite_eq_right (mem_erase.mp hi).1]
      _ = _ := by simp
  unfold variance
  rw [em, ← sum_erase_add _ _ (mem_univ (0 : Fin (n+1))), erase]
  simp only [spike, ite_true, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, m]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem miss_sd (n : ℕ) : sd (spike n) (univ.erase 0) = 0 := by
  have hsum : (∑ i ∈ (univ : Finset (Fin (n+1))).erase 0, spike n i) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (mem_erase.mp hi).1
  have hm : mean (spike n) (univ.erase 0) = 0 := by simp [mean, hsum]
  have hvar : variance (spike n) (univ.erase 0) = 0 := by
    unfold variance
    rw [hm, sum_eq_zero, zero_div]
    intro i hi
    simp [spike, (mem_erase.mp hi).1]
  simp [sd, hvar]

theorem proposal_too_small {n : ℕ} (hn : 9 ≤ n) :
    radius (n+1) n (confidence n) < sd (spike n) univ := by
  have he : 9 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hp' : 0 < (n : ℝ)+1 := by linarith
  have hr : rho (n+1) n = 1/(n : ℝ) := by
    rw [rho, ite_eq_right (show ¬2*n ≤ n+1 by omega), Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have ratio : 3/confidence n = 32*(((n : ℝ)+1)/10) := by
    unfold confidence
    field_simp
    ring
  have hl : Real.log (3/confidence n) < ((n : ℝ)-2)/2 := by
    rw [ratio, Real.log_mul (by norm_num) (by positivity)]
    linarith [log32, Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1)/10 by positivity)]
  have hl' : 0 ≤ Real.log (3/confidence n) := by
    apply Real.log_nonneg
    rw [ratio]
    linarith
  have hs : 2*Real.log (3/confidence n) * ((n : ℝ)+1)^2 < (n : ℝ)^3 := by
    linarith only [mul_lt_mul_of_pos_right hl (show 0 < ((n : ℝ)+1)^2 by positivity), he]
  rw [radius, hr, sd, spike_variance, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_lt_sqrt (by positivity)
  field_simp
  linarith only [hs]

theorem failure_lower {n : ℕ} (hn : 9 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ failure (spike n) n (confidence n) := by
  let draws := powersetCard n (univ : Finset (Fin (n+1)))
  have hd : draws.card = n+1 := by
    simp [draws, card_powersetCard, Nat.choose_succ_self_right]
  have hmem : (univ.erase 0 : Finset (Fin (n+1))) ∈ draws := by
    simp [draws]
  have hit : 1 ≤ (draws.filter (fun s => sd (spike n) s + radius (n+1) n (confidence n) ≤
      sd (spike n) univ)).card := by
    apply card_pos.mpr
    refine ⟨univ.erase 0, mem_filter.mpr ⟨hmem, ?_⟩⟩
    rw [miss_sd, zero_add]
    exact (proposal_too_small hn).le
  unfold failure
  dsimp only
  rw [show (powersetCard n (univ : Finset (Fin (n+1)))).card = n+1 from hd,
    Nat.cast_add, Nat.cast_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hit

/-- Every N = n+1 ≥ 10 admits a range-one counterexample, with the exact
confidence level 15/(16N). Both endpoints occur in the population. -/
theorem remark_4_2_false (n : ℕ) (hn : 9 ≤ n) :
    ∃ (v : Fin (n+1) → ℝ) (δ : ℝ), (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧ 0 < δ ∧ δ < 1 ∧
      δ < failure v n δ := by
  have ht : 9 ≤ (n : ℝ) := by exact_mod_cast hn
  have hi : 1 < n+1 := by omega
  refine ⟨spike n, confidence n, ?_, ⟨⟨1,hi⟩, ?_⟩, ⟨0, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    unfold spike
    split <;> norm_num
  · have hne : (⟨1,hi⟩ : Fin (n+1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      exact Nat.one_ne_zero this
    exact ite_eq_right hne
  · simp [spike]
  · unfold confidence
    positivity
  · unfold confidence
    exact (div_lt_one (by positivity)).mpr (by linarith)
  · apply lt_of_lt_of_le _ (failure_lower hn)
    unfold confidence
    field_simp
    norm_num

#print axioms mean
#print axioms variance
#print axioms sd
#print axioms rho
#print axioms radius
#print axioms failure
#print axioms spike
#print axioms confidence
#print axioms spike_variance
#print axioms miss_sd
#print axioms proposal_too_small
#print axioms failure_lower
#print axioms remark_4_2_false
end SamplingDeficit
