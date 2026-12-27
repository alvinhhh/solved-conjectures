import BurnsLoad
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace CommitteePeak

/-- Efficiency in bits for the twelve boxes, as a function of integer load. -/
def bits (hit : ℕ → ℝ) (n : ℕ) : ℝ :=
  -((n : ℝ) * Real.log (hit n)) / (12 * Real.log 2)

/-- Strict peak at a positive load. -/
def UniquePeak (hit : ℕ → ℝ) (j : ℕ) : Prop :=
  1 ≤ j ∧ ∀ n : ℕ, 1 ≤ n → n ≠ j → bits hit n < bits hit j

theorem bits_lt {f g : ℕ → ℝ} {m n : ℕ}
    (h : 0 < g n ^ n) (hlt : g n ^ n < f m ^ m) :
    bits f m < bits g n := by
  have hc := Real.log_lt_log h hlt
  rw [Real.log_pow, Real.log_pow] at hc
  exact div_lt_div_of_pos_right (neg_lt_neg hc)
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

theorem peak_one : UniquePeak one 8 :=
  ⟨by decide, fun _ hn he => bits_lt (by norm_num [one]) (one_min hn he)⟩

theorem peak_two : UniquePeak two 4 :=
  ⟨by decide, fun _ hn he => bits_lt (by norm_num [two]) (two_min hn he)⟩

theorem twelve :
    UniquePeak one 8 ∧ UniquePeak two 4 ∧ bits two 4 < bits one 8 ∧
    ∀ n : ℕ, 1 ≤ n → bits two n < bits one 8 :=
  ⟨peak_one, peak_two, bits_lt (by norm_num [one]) reversal,
    fun _ hn => bits_lt (by norm_num [one]) (all_loads hn)⟩

#print axioms bits
#print axioms UniquePeak
#print axioms bits_lt
#print axioms peak_one
#print axioms peak_two
#print axioms twelve

end CommitteePeak
