import StarFinite
import StarLarge
import StarCriterion

namespace Reduction
open StarPlay

theorem pure_iff (N : ℕ) : Pure N ↔ N ≤ 5 := by
  constructor
  · intro p
    by_contra! b
    by_cases a : N = 6
    · subst N
      exact six p
    by_cases c : N = 7
    · subst N
      exact seven p
    exact large (by omega) p
  · intro b
    cases N with
    | zero => intro A; rw [no_moves,no_moves]
    | succ N => exact reduction_of_test (small (by omega) b)

/-- Main classification with actual connected graph play and deleted zero residues. -/
theorem classification (N : ℕ) :
    (∀ A : List ℕ, grundy edge (interval N) (star A) =
      grundy edge (interval N) (star (reduce N A))) ↔ N ≤ 5 := by
  rw [← pure_iff]
  change (∀ A, v N A = v N (positive (red N A))) ↔ ∀ A, v N A = v N (red N A)
  exact forall_congr' fun A => by rw [← strip N (red N A)]

theorem positive_classification {N : ℕ} (h : 1 ≤ N) :
    (∀ A, v N A = v N (reduce N A)) ↔ 1 ≤ N ∧ N ≤ 5 :=
  (classification N).trans (and_iff_right h).symm

/-- Even if each fixed list of other arms can choose its own period. -/
theorem row_classification (N : ℕ) :
    (∀ A, ∃ p, RowPeriod N A p) ↔ N ≤ 5 :=
  (pure_rows N).symm.trans (pure_iff N)

theorem no_pure_period {N : ℕ} (h : 6 ≤ N) :
    ∃ A, ∀ p > 0, ∃ x, v N ((x+p)::A) ≠ v N (x::A) := by
  by_contra! q
  have b := (row_classification N).mp (by
    intro A
    obtain ⟨p,t,g⟩ := q A
    exact ⟨p,t,g⟩)
  omega

end Reduction
