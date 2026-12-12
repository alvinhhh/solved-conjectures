import PivotOrders
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

namespace VoteScale
open Finset
variable {α : Type} [DecidableEq α]

/-- Pivot indicator in a given order with initial weight a. -/
private def crosses (w : α → ℕ) (T a : ℕ) (l : List α) (i : α) : ℚ :=
  if T ≤ a + (∑ j ∈ (l.takeWhile (· != i)).toFinset, w j) + w i ∧
      a + (∑ j ∈ (l.takeWhile (· != i)).toFinset, w j) < T then 1 else 0

/-- An order has one pivot exactly when its cumulative weight crosses the quota. -/
private theorem count_crossings (w : α → ℕ) (T a : ℕ) (l : List α) (hl : l.Nodup) :
    ∑ i ∈ l.toFinset, crosses w T a l i =
      if T ≤ a + (∑ j ∈ l.toFinset, w j) ∧ a < T then (1 : ℚ) else 0 := by
  induction l generalizing a with
  | nil =>
    simp only [List.toFinset_nil, sum_empty, Nat.add_zero]
    exact (ite_eq_right (by omega : ¬(T ≤ a ∧ a < T))).symm
  | cons x l ih =>
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hl
    have hnot : x ∉ l.toFinset := by simpa using hx
    have hhead : crosses w T a (x :: l) x =
        if T ≤ a + w x ∧ a < T then (1 : ℚ) else 0 := by
      simp [crosses]
    have htail : ∑ i ∈ l.toFinset, crosses w T a (x :: l) i =
        ∑ i ∈ l.toFinset, crosses w T (a + w x) l i := by
      refine sum_congr rfl ?_
      intro i hi
      have hne : x ≠ i := fun h => hnot (h.symm ▸ hi)
      have heq : (x :: l).takeWhile (· != i) = x :: l.takeWhile (· != i) := by
        simp [hne]
      have hx' : x ∉ (l.takeWhile (· != i)).toFinset := by
        intro h
        exact hx ((List.takeWhile_prefix (· != i)).mem (List.mem_toFinset.mp h))
      unfold crosses
      rw [heq, List.toFinset_cons, sum_insert hx', ← Nat.add_assoc a]
    rw [List.toFinset_cons, sum_insert hnot, sum_insert hnot, hhead, htail, ih _ hnd]
    split <;> split <;> split <;> first | omega | simp

variable [Fintype α]

/-- Shapley–Shubik power, averaged over all labelled permutations. -/
noncomputable def index (w : α → ℕ) (T : ℕ) (i : α) : ℚ :=
  GLT.orderMean i (fun S => if T ≤ (∑ j ∈ S, w j) + w i ∧ (∑ j ∈ S, w j) < T
    then 1 else 0)

theorem index_nonneg (w : α → ℕ) (T : ℕ) (i : α) : 0 ≤ index w T i := by
  unfold index GLT.orderMean
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro l _
  dsimp only
  split
  · exact zero_le_one
  · exact le_rfl

theorem efficient (w : α → ℕ) (T : ℕ) (ht : 0 < T) (hu : T ≤ ∑ i, w i) :
    ∑ i, index w T i = 1 := by
  have heach : ∀ l ∈ (univ : Finset α).toList.permutations.toFinset,
      ∑ i, (if T ≤ (∑ j ∈ (l.takeWhile (· != i)).toFinset, w j) + w i ∧
          (∑ j ∈ (l.takeWhile (· != i)).toFinset, w j) < T then (1 : ℚ) else 0) = 1 := by
    intro l hl
    rw [List.mem_toFinset, List.mem_permutations] at hl
    have hnd := hl.nodup_iff.mpr (univ : Finset α).nodup_toList
    have he : l.toFinset = univ := by
      ext i
      rw [List.mem_toFinset, hl.mem_iff, Finset.mem_toList]
    simpa only [crosses, he, Nat.zero_add, ite_eq_left (And.intro hu ht)]
      using count_crossings w T 0 l hnd
  unfold index GLT.orderMean
  rw [← sum_div, sum_comm, sum_congr rfl heach, sum_const, nsmul_eq_mul, mul_one,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (univ : Finset α).nodup_toList),
    List.length_permutations, Finset.length_toList, card_univ]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

#print axioms index_nonneg
#print axioms efficient
end VoteScale
