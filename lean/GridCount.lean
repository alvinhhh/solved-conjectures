import GridGlue
import GridFibonacci
import GridPoints

/-!
McDonough, Reitebuch and Skrodzki, Combinatorial and asymptotic results on
the neighborhood grid, Discrete Applied Mathematics 372 (2025), 48–64,
Conjecture 6.15.

Theorem `conjecture_6_15` counts actual normalized point sets.
`permutation_count` is the x-indexed version, and `classification` characterizes
all its maximizers. Zero-based coordinates translate the ranks by one.
-/
namespace Grid
open scoped Classical

/-- An involution with displacement at most one pairs exactly the moved
labels with their neighbors. Fixed labels correspond to singleton blocks. -/
def AdjacentSwaps {n : ℕ} (p : Points n) := Near p ∧ Function.Involutive p

lemma up_iff_swaps {n : ℕ} (p : Points n) : Up p ↔ AdjacentSwaps p := by
  rw [up_iff_near]
  refine ⟨fun hp => ⟨hp,?_⟩,fun h => h.1⟩
  intro i
  let j := p.symm i
  have e : p j = i := p.apply_symm_apply i
  have hi := hp i
  have hj := hp j
  rw [e] at hj
  by_cases h : p i = i
  · rw [h,h]
  have ne : j ≠ i := by intro t; rw [t] at e; exact h e
  have eq : p i = j := by
    rcases lt_or_gt_of_ne h with l|l
    · have b := (cut p (· ≤ i) (by
        intro k hk
        by_cases t : k = i
        · subst k; exact l.le
        have := hp k
        omega) j).mp e.le
      omega
    · have b := (cut p (i ≤ ·) (by
        intro k hk
        by_cases t : k = i
        · subst k; exact l.le
        have := hp k
        omega) j).mp e.ge
      omega
  exact (congrArg p eq).trans e

theorem swap_classification {w h n : ℕ} (size : n = w*h) (hw : 1 < w) (hh : 1 < h)
    (hn : 4 < n) (p : Points n) :
    Maximal w h p ↔ AdjacentSwaps p ∨ AdjacentSwaps (flipY p) := by
  rw [classification size hw hh hn, ← up_iff_swaps, ← up_iff_swaps, up_flip]
  rfl

theorem permutation_count {w h n : ℕ} (size : n = w*h) (hw : 1 < w) (hh : 1 < h)
    (hn : 4 < n) :
    Fintype.card {p : Points n // Maximal w h p} = 2 * Nat.fib (n+1) := by
  have disj (p : Points n) (u : Up p) (d : Down p) : False := by
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨2,by omega⟩
    have e : i.val+2 ≤ j.val := le_rfl
    exact (u i j e).not_gt (d i j e)
  rw [card_split Up Down (Maximal w h) (classification size hw hh hn) disj,
    count_up, count_down, Nat.two_mul]

theorem conjecture_6_15 (w h : ℕ) (hw : 1 < w) (hh : 1 < h) (hn : 4 < w*h) :
    Fintype.card {S : PointSet (w*h) // PointMaximal w h S} =
      2 * Nat.fib (w*h+1) := by
  exact (Fintype.card_congr (Equiv.subtypeEquiv (pointEquiv (w*h))
    (fun S => pointMaximal_iff w h S))).trans (permutation_count rfl hw hh hn)

#print axioms Grid.classification
#print axioms Grid.swap_classification
#print axioms Grid.pointCount_eq
#print axioms Grid.count_up
#print axioms Grid.permutation_count
#print axioms Grid.conjecture_6_15
end Grid
