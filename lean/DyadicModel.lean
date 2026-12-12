import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace DyadicMeans

def w (j : ℕ) : ℝ := (1/2 : ℝ)^j

/-- Atom index i represents the positive integer i+1. -/
def x (i : ℕ) : ℝ := (i : ℝ) + 1

def Tail (k : ℕ) (p : ℕ → ℝ) : Prop :=
  ∀ i, k ≤ i+1 → p i = w (i+1)

/-- The permutation fixes zero and every integer from k onward. -/
def Permuted (k : ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ σ : Equiv.Perm ℕ, σ 0 = 0 ∧ (∀ j, k ≤ j → σ j = j) ∧
    ∀ i, p i = w (σ (i+1))

/-- The target is 8/(3·2ⁿ) for n=m+1 slots. -/
def target (m : ℕ) : ℝ := 8 * w (m+1) / 3

abbrev Code (m : ℕ) := Fin (m+1) → ℝ

variable {m : ℕ}

def nearest (a : Code m) (i : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => (x i - a j)^2)

def cost (p : ℕ → ℝ) (a : Code m) : ℝ := ∑' i, p i * nearest a i

/-- Arbitrary real slots, allowing repetition and hence any nonempty code of size at most m+1. -/
def Best (p : ℕ → ℝ) (a : Code m) : Prop :=
  ∀ b : Code m, cost p a ≤ cost p b

theorem w_pos (i : ℕ) : 0 < w i := by unfold w; positivity

theorem w_succ (i : ℕ) : w (i+1) = w i / 2 := by
  unfold w
  rw [pow_succ]
  ring

theorem nearest_le (a : Code m) (i : ℕ) (j : Fin (m+1)) :
    nearest a i ≤ (x i - a j)^2 :=
  Finset.inf'_le (fun z => (x i - a z)^2) (Finset.mem_univ j)

theorem nearest_attains (a : Code m) (i : ℕ) :
    ∃ j, nearest a i = (x i - a j)^2 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun z => (x i - a z)^2)
  exact ⟨j, hj⟩

theorem nearest_nonneg (a : Code m) (i : ℕ) : 0 ≤ nearest a i := by
  obtain ⟨j, hj⟩ := nearest_attains a i
  rw [hj]
  exact sq_nonneg _

#print axioms w_pos
#print axioms w_succ
#print axioms nearest_le
#print axioms nearest_attains
#print axioms nearest_nonneg

end DyadicMeans
