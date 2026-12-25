import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Fine-grid distinct-step test witness (arXiv:2610.24197, Example 4.2).
`shifted m i` counts the thresholds `m, 2m, 4m-1, 4m` reached by `i`.
-/

namespace GridScale

/-- Indicator that the index `i` has reached the threshold `c`. -/
def reached (c i : ℕ) : ℕ := if c ≤ i then 1 else 0

/-- Number of the thresholds `m, 2m, 4m-1, 4m` reached by `i`. -/
def shifted (m i : ℕ) : ℕ :=
  reached m i + reached (2 * m) i + reached (4 * m - 1) i + reached (4 * m) i

/-- Test values `0,1,2,2,3,4,4,6,6,8,8` for `t = 0..10`, zero otherwise. -/
def witness : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 4
  | 7 => 6
  | 8 => 6
  | 9 => 8
  | 10 => 8
  | _ => 0

theorem reached_cases (c i : ℕ) :
    (c ≤ i ∧ reached c i = 1) ∨ (i < c ∧ reached c i = 0) := by
  by_cases h : c ≤ i
  · exact Or.inl ⟨h, by simp [reached, h]⟩
  · exact Or.inr ⟨Nat.lt_of_not_le h, by simp [reached, h]⟩

theorem shift_steps (m : ℕ) (hm : 2 ≤ m) (i : ℕ) :
    shifted m i ≤ shifted m (i + 1) ∧ shifted m (i + 1) ≤ shifted m i + 1 := by
  unfold shifted
  have h1 := reached_cases m i
  have h2 := reached_cases (2 * m) i
  have h3 := reached_cases (4 * m - 1) i
  have h4 := reached_cases (4 * m) i
  have k1 := reached_cases m (i + 1)
  have k2 := reached_cases (2 * m) (i + 1)
  have k3 := reached_cases (4 * m - 1) (i + 1)
  have k4 := reached_cases (4 * m) (i + 1)
  omega

theorem shift_sum_prefix (m n : ℕ) :
    ∑ i ∈ Finset.range n, shifted m i
      = (n - m) + (n - 2 * m) + (n - (4 * m - 1)) + (n - 4 * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold shifted
    have h1 := reached_cases m n
    have h2 := reached_cases (2 * m) n
    have h3 := reached_cases (4 * m - 1) n
    have h4 := reached_cases (4 * m) n
    omega

theorem shift_sum (m : ℕ) (hm : 2 ≤ m) :
    ∑ i ∈ Finset.range (6 * m), shifted m i = 13 * m + 1 := by
  rw [shift_sum_prefix]
  omega

theorem shift_test (m : ℕ) (hm : 2 ≤ m) (i j t : ℕ) (hi : i < 6 * m) (hj : j < 6 * m)
    (ht : t < 11) (h : i + j + 1 = (t + 1) * m) :
    witness t ≤ shifted m i + shifted m j := by
  unfold shifted
  have h1 := reached_cases m i
  have h2 := reached_cases (2 * m) i
  have h3 := reached_cases (4 * m - 1) i
  have h4 := reached_cases (4 * m) i
  have k1 := reached_cases m j
  have k2 := reached_cases (2 * m) j
  have k3 := reached_cases (4 * m - 1) j
  have k4 := reached_cases (4 * m) j
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8
      ∨ t = 9 ∨ t = 10 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [witness] at * <;> omega

end GridScale

#print axioms GridScale.reached
#print axioms GridScale.shifted
#print axioms GridScale.witness
#print axioms GridScale.reached_cases
#print axioms GridScale.shift_steps
#print axioms GridScale.shift_sum_prefix
#print axioms GridScale.shift_sum
#print axioms GridScale.shift_test
