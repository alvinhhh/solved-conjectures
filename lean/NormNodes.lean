import NormChain
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Consecutive products in a compound sequence. -/
namespace InfinityGap
open Finset
variable {a b : ℕ → ℕ} {m i j : ℕ}

theorem node_pos (h : Compound a b m) (hi : i ≤ m) : 0 < node a b m i := by
  unfold node
  refine Nat.mul_pos (prod_pos ?_) (prod_pos ?_)
  · intro k hk
    obtain ⟨ha, hb⟩ := h.1 k (lt_of_lt_of_le (mem_range.mp hk) hi)
    omega
  · intro k hk
    exact lt_trans Nat.zero_lt_one (h.1 k (mem_Ico.mp hk).2).1

theorem step_eq (_h : Compound a b m) (hi : i < m) :
    node a b m i * b i = node a b m (i+1) * a i := by
  rw [node, node, prod_eq_prod_Ico_succ_bot hi a, prod_range_succ]
  ac_rfl

theorem node_lt (h : Compound a b m) (hij : i < j) (hj : j ≤ m) :
    node a b m i < node a b m j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hjm : j < m := hj
    have step := Nat.mul_lt_mul_of_pos_left (h.1 j hjm).2 (node_pos h hjm.le)
    rw [step_eq h hjm] at step
    have lt := Nat.lt_of_mul_lt_mul_right step
    by_cases he : i = j
    · subst i
      exact lt
    · exact lt_trans (ih (by omega) hjm.le) lt

theorem tail_dvd (b a : ℕ → ℕ) (m : ℕ) (i : Fin m) : b 0 ∣ tail a b m i := by
  rw [tail, node, prod_range_succ']
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _

theorem head_coprime (h : Compound a b m) : Nat.Coprime (node a b m 0) (b 0) := by
  rw [node, range_zero, prod_empty, Nat.one_mul, Nat.coprime_prod_left_iff]
  intro k hk
  exact h.2 k (mem_Ico.mp hk).2 0 (Nat.zero_le k)

end InfinityGap
