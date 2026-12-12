import StreamAnswer
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Convert the finite bit-count bound into a uniform lower estimate
with the natural logarithm. The multiplier is independent of the horizon. -/
noncomputable section
namespace BinomialRows.Stream
open Weighted

def growth (q d n : ℕ) : ℝ :=
  ((n : ℝ)^(2*d+1) / (Real.log n)^upper_degree d) ^ (q-1)

def factor (q d γ : ℕ) : ℝ :=
  (constant q d γ : ℝ) * (2 / Real.log 2) ^ (upper_degree d*(q-1))

theorem factor_pos (q d γ : ℕ) (hd : 1 ≤ d) : 0 < factor q d γ := by
  have hc := constant_pos q d γ hd
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold factor
  positivity

private theorem digit_log {n : ℕ} (hn : 2 ≤ n) :
    ((n.log2+1 : ℕ) : ℝ) ≤ 2 / Real.log 2 * Real.log n := by
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (2:ℝ)^n.log2 ≤ n := by
    exact_mod_cast Nat.log2_self_le (show n ≠ 0 by omega)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ h₂,Nat.cast_add,Nat.cast_one,add_mul,one_mul,two_mul]
  exact add_le_add h (Real.log_le_log (by norm_num) hx)

theorem lower_log {q d γ n S : ℕ} (hn : 2 ≤ n) (h : Lower q d γ n S) :
    growth q d n ≤ factor q d γ * S := by
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_pos (show 1 < (n:ℝ) by linarith)
  have h' : (n:ℝ)^((2*d+1)*(q-1)) ≤
      (constant q d γ:ℝ) * S * ((n.log2+1:ℕ):ℝ)^(upper_degree d*(q-1)) := by
    unfold Lower at h
    exact_mod_cast h
  unfold growth factor
  rw [div_pow, ← pow_mul, ← pow_mul,div_le_iff₀ (by positivity)]
  refine h'.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (digit_log hn) _) (by positivity)).trans ?_)
  rw [mul_pow (2 / Real.log 2)]
  exact le_of_eq (by ring)

end BinomialRows.Stream

#print axioms BinomialRows.Stream.growth
#print axioms BinomialRows.Stream.factor
#print axioms BinomialRows.Stream.factor_pos
#print axioms BinomialRows.Stream.lower_log
