import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Large neighborhoods in a bipartite graph of density at least three quarters. -/

namespace CayleyDense

variable {P Q : Type*} [Fintype P]

/-- Rows whose neighborhoods contain at least five eighths of the opposite side. -/
def denseRows (W : P → Finset Q) (u : ℕ) : Finset P :=
  Finset.univ.filter fun x => 5 * u ≤ 8 * (W x).card

theorem mem_denseRows_iff (W : P → Finset Q) (u : ℕ) (x : P) :
    x ∈ denseRows W u ↔ 5 * u ≤ 8 * (W x).card := by
  simp [denseRows]

variable [Fintype Q]

/-- Count at most five eighths of a row for each vertex, then allow the
remaining three eighths only at vertices in the selected set. -/
theorem denseRows_card (W : P → Finset Q) {u : ℕ}
    (hp : Fintype.card P = u) (hq : Fintype.card Q = u)
    (hd : 3 * u ^ 2 ≤ 4 * ∑ x, (W x).card) :
    u ≤ 3 * (denseRows W u).card := by
  classical
  let B := denseRows W u
  have hrow : ∀ x ∈ (Finset.univ : Finset P),
      8 * (W x).card ≤ 5 * u + (if x ∈ B then 3 * u else 0) := by
    intro x _
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx]
      have h := Finset.card_le_univ (W x)
      rw [hq] at h
      omega
    · rw [ite_eq_right hx]
      have h : ¬ 5 * u ≤ 8 * (W x).card := fun he =>
        hx ((mem_denseRows_iff W u x).mpr he)
      omega
  have htotal : 8 * (∑ x, (W x).card) ≤ 5 * (u * u) + 3 * (B.card * u) := by
    have hB : Finset.univ.filter (fun x => x ∈ B) = B := by ext; simp
    calc
      _ = ∑ x, 8 * (W x).card := Finset.mul_sum _ _ _
      _ ≤ ∑ x, (5 * u + (if x ∈ B then 3 * u else 0)) := Finset.sum_le_sum hrow
      _ = u * (5 * u) + B.card * (3 * u) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, hB]
        simp [hp]
      _ = _ := by rw [mul_left_comm u 5, mul_left_comm B.card 3]
  change u ≤ 3 * B.card
  rcases Nat.eq_zero_or_pos u with hz | hu
  · omega
  · apply Nat.le_of_mul_le_mul_right _ hu
    rw [mul_assoc]
    rw [sq] at hd
    omega

/-- Two selected neighborhoods overlap in at least one quarter of the opposite side. -/
theorem inter_card [DecidableEq Q] (W : P → Finset Q) {u : ℕ}
    (hq : Fintype.card Q = u) {x y : P}
    (hx : x ∈ denseRows W u) (hy : y ∈ denseRows W u) :
    u ≤ 4 * (W x ∩ W y).card := by
  have h₁ := (mem_denseRows_iff W u x).mp hx
  have h₂ := (mem_denseRows_iff W u y).mp hy
  have h₃ := Finset.card_union_add_card_inter (W x) (W y)
  have h₄ := Finset.card_le_univ (W x ∪ W y)
  rw [hq] at h₄
  omega

/-- At density at least three quarters, at least one third of the rows meet the
threshold, and every pair of them has at least one quarter of the columns in common. -/
theorem dense [DecidableEq Q] (W : P → Finset Q) {u : ℕ}
    (hp : Fintype.card P = u) (hq : Fintype.card Q = u)
    (hd : 3 * u ^ 2 ≤ 4 * ∑ x, (W x).card) :
    u ≤ 3 * (denseRows W u).card ∧
      ∀ x ∈ denseRows W u, ∀ y ∈ denseRows W u, u ≤ 4 * (W x ∩ W y).card :=
  ⟨denseRows_card W hp hq hd, fun _ hx _ hy => inter_card W hq hx hy⟩

#print axioms mem_denseRows_iff
#print axioms denseRows_card
#print axioms inter_card
#print axioms dense

end CayleyDense
