import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace CircularCost
open Finset

def loss (n : ℕ) (z : ℕ → ℝ) (c : ℝ) : ℝ := ∑ i ∈ range n, |z i - c|

def weight (n i : ℕ) : ℝ := ↑(min i (n-i))

def gaps (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, weight n i * (z i - z (i-1))

theorem difference (n : ℕ) (z : ℕ → ℝ) (c : ℝ) :
    gaps n z = ∑ i ∈ range n, (weight n i - weight n (i+1)) * (z i - c) := by
  let g := fun i => weight n i * (z (i-1) - c)
  have cancel : ∑ i ∈ range n, (g (i+1) - g i) = 0 := by
    rw [sum_range_sub]
    simp [g,weight]
  rw [← sub_eq_zero, gaps, ← sum_sub_distrib]
  refine Eq.trans ?_ cancel
  apply sum_congr rfl
  intro i _
  simp only [g,Nat.add_sub_cancel]
  ring

private theorem slopes {n i : ℕ} (hi : i < n) :
    (i < n/2 ∧ weight n i - weight n (i+1) = -1) ∨
    (i = n/2 ∧ weight n i - weight n (i+1) = 0) ∨
    (n/2 ≤ i ∧ weight n i - weight n (i+1) = 1) := by
  unfold weight
  by_cases low : i < n/2
  · left
    refine ⟨low,?_⟩
    have e : min (i+1) (n-(i+1)) = min i (n-i) + 1 := by omega
    rw [e,Nat.cast_add,Nat.cast_one]
    ring
  right
  by_cases odd : n = 2*i+1
  · left
    have e : min (i+1) (n-(i+1)) = min i (n-i) := by omega
    exact ⟨by omega,by rw [e,sub_self]⟩
  right
  refine ⟨by omega,?_⟩
  have e : min i (n-i) = min (i+1) (n-(i+1)) + 1 := by omega
  rw [e,Nat.cast_add,Nat.cast_one]
  ring

theorem lower (n : ℕ) (z : ℕ → ℝ) (c : ℝ) : gaps n z ≤ loss n z c := by
  rw [difference n z c]
  apply sum_le_sum
  intro i hi
  rcases slopes (mem_range.mp hi) with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩
  · rw [e,neg_one_mul]; exact neg_le_abs _
  · rw [e,zero_mul]; exact abs_nonneg _
  rw [e,one_mul]; exact le_abs_self _

theorem median {n : ℕ} (z : ℕ → ℝ)
    (sorted : ∀ i j : ℕ, i ≤ j → j < n → z i ≤ z j) :
    loss n z (z (n/2)) = gaps n z := by
  rw [difference n z (z (n/2))]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rcases slopes lt with ⟨a,e⟩ | ⟨a,e⟩ | ⟨a,e⟩
  · rw [e,neg_one_mul,abs_of_nonpos (sub_nonpos.mpr (sorted i _ a.le (by omega)))]
  · rw [e,a,sub_self,abs_zero,zero_mul]
  rw [e,one_mul,abs_of_nonneg (sub_nonneg.mpr (sorted _ i a lt))]

end CircularCost

#print axioms CircularCost.loss
#print axioms CircularCost.weight
#print axioms CircularCost.gaps
#print axioms CircularCost.difference
#print axioms CircularCost.lower
#print axioms CircularCost.median
