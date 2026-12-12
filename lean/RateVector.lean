import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ParallelRates

/-- A basic l-vector, with the positive coordinates before the negative coordinates. -/
def Basic {m : ℕ} (v : Fin (m + 1) → ℝ) : Prop := by
  classical
  exact v 0 = 1 ∧
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ m + 1 ∧
      (∀ i : Fin (m + 1), i.val < p → v i = 0 ∨ v i = 1) ∧
      (∀ i : Fin (m + 1), p ≤ i.val → v i = 0 ∨ v i = -1) ∧
      (Finset.univ.filter (fun i : Fin (m + 1) => v i = -1)).card ≤
        (Finset.univ.filter (fun i : Fin (m + 1) => v i = 1)).card

/-- The difference `s - r` is a nonnegative linear combination of basic l-vectors. -/
def LLarger {m : ℕ} (r s : Fin (m + 1) → ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → Fin (m + 1) → ℝ),
    (∀ j : Fin n, 0 ≤ c j) ∧
    (∀ j : Fin n, Basic (v j)) ∧
    ∀ i : Fin (m + 1), s i - r i = ∑ j : Fin n, c j * v j i

/-- One initial rate `a`, followed by `m` copies of `b`. -/
def rates (m : ℕ) (a b : ℝ) (i : Fin (m + 1)) : ℝ :=
  if i = 0 then a else b

theorem rates_pos (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i, 0 < rates m a b i := by
  intro i
  by_cases hi : i = 0
  · simpa only [rates, ite_eq_left hi] using ha
  · simpa only [rates, ite_eq_right hi] using hb

#print axioms rates_pos

theorem rates_sorted (m : ℕ) {a b : ℝ} (h : a ≤ b) :
    Monotone (rates m a b) := by
  intro i j hij
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      exact le_rfl
    · simpa [rates, hj] using h
  · have hj : j ≠ 0 := by
      intro hj
      subst j
      exact hi (le_antisymm hij (Fin.zero_le i))
    simp only [rates, ite_eq_right hi, ite_eq_right hj, le_refl]

#print axioms rates_sorted

theorem common_basic (m : ℕ) (a b : ℝ) :
    Basic (fun i => rates m (a + 1) (b + 1) i - rates m a b i) := by
  classical
  have hdiff :
      (fun i => rates m (a + 1) (b + 1) i - rates m a b i) =
        (fun _ : Fin (m + 1) => (1 : ℝ)) := by
    funext i
    by_cases hi : i = 0 <;> simp [rates, hi]
  rw [hdiff]
  refine ⟨rfl, m + 1, Nat.succ_le_succ (Nat.zero_le m), le_rfl, ?_, ?_, ?_⟩
  · intro i _
    exact Or.inr rfl
  · intro i hi
    exact False.elim ((Nat.not_le_of_lt i.isLt) hi)
  · have hne : (1 : ℝ) ≠ -1 :=
      ne_of_gt ((neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1)).trans zero_lt_one)
    simp [hne]

#print axioms common_basic

theorem common_shift (m : ℕ) (a b : ℝ) :
    LLarger (rates m a b) (rates m (a + 1) (b + 1)) := by
  refine ⟨1, (fun _ => 1),
    (fun _ i => rates m (a + 1) (b + 1) i - rates m a b i), ?_, ?_, ?_⟩
  · intro j
    exact zero_le_one
  · intro j
    exact common_basic m a b
  · intro i
    simp only [Fin.sum_univ_one, one_mul]

#print axioms common_shift

end ParallelRates
