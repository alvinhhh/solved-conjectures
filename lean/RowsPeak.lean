import RowsParams
import Mathlib.Data.Nat.Find

namespace TernaryRows

private theorem square_bound {N a b q h d j : ℕ} (v : Valid N a b q h d)
    (hj : j ≤ b + q) : h + j * j < a * b := by
  have hb := v.b_high
  have hq := v.q_high
  have hh := v.h_high
  have hn := v.large
  have hj' : j ≤ 5 * N := by omega
  have upper := Nat.mul_le_mul hj' hj'
  have lower := Nat.mul_le_mul v.a_low v.b_low
  rw [Nat.mul_assoc, Nat.mul_left_comm N 5 N] at upper
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm N 2 N] at lower
  omega

private theorem high_bound {N a b q h d e f : ℕ} (v : Valid N a b q h d)
    (hp : High a b q h d e f) : d + f + min e (b + q) < 3 * a := by
  have hs := square_bound v (Nat.min_le_right e (b + q))
  unfold High at hp
  apply Nat.lt_of_not_ge
  intro hle
  have hm := Nat.mul_le_mul_right (min e (b + q)) hle
  rw [Nat.add_mul] at hm
  omega

theorem peak {N a b q h d e : ℕ} (v : Valid N a b q h d) (he : b < 2*e) :
    ∃ f : ℕ, f ≤ 96*N ∧ a ≤ d+f ∧ High a b q h d e f ∧ ¬ High a b q h d e (f+1) := by
  have ha := v.a_low
  have hd := v.d_high
  have hstart : High a b q h d e (a - d) := by
    have hj : b ≤ 2 * min e (b + q) := by omega
    have hm := Nat.mul_le_mul_left a hj
    rw [Nat.mul_left_comm a 2] at hm
    unfold High
    rw [Nat.add_sub_of_le (show d ≤ a by omega), Nat.mul_assoc 3 a]
    omega
  let _ : DecidablePred (High a b q h d e) := fun _ => by
    unfold High
    infer_instance
  have hle : a - d ≤ 3 * a := by omega
  let f := Nat.findGreatest (High a b q h d e) (3 * a)
  have hf : High a b q h d e f := Nat.findGreatest_spec hle hstart
  have hlo : a - d ≤ f := Nat.le_findGreatest hle hstart
  have hhi := high_bound v hf
  have hu := v.a_high
  refine ⟨f, by omega, by omega, hf, ?_⟩
  exact Nat.findGreatest_is_greatest (P := High a b q h d e) (n := 3 * a)
    (Nat.lt_succ_self f) (by omega)

theorem rising {N a b q h d e f : ℕ} (v : Valid N a b q h d) (he : b < 2*e)
    (hj : e < b+q) (hp : High a b q h d e f) : High a b q h d (e+1) (f+1) := by
  -- The step holds throughout the uncapped range.
  have _ := he
  have hhi := high_bound v hp
  unfold High at hp ⊢
  rw [Nat.min_eq_left (Nat.le_of_lt hj)] at hp hhi
  rw [Nat.min_eq_left (Nat.succ_le_of_lt hj), ← Nat.add_assoc d f 1,
    Nat.mul_succ, Nat.add_mul, Nat.one_mul, Nat.mul_succ]
  omega

end TernaryRows
