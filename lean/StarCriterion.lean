import StarTable
import StarRows

/-!
# Pure arm reduction for interval connected subtraction

A position is the induced subgraph on a finite vertex set. A move removes a
nonempty connected set of at most N vertices, leaving a connected graph
(possibly empty). `star A` includes the hub even for the empty list.

The finite criterion bounds the two largest arms and the sum of the rest.
Its sufficiency uses strong induction on the original sum. The exceptional
domain is closed under shortening any arm, so the finite checks evaluate
the actual game there without assuming periodicity. For the infinite
negative range the upper diagonal calculation uses only the mex recursion.
-/

namespace Reduction
open StarPlay

def reduce (N : ℕ) (A : List ℕ) : List ℕ := positive (red N A)

theorem strip (N : ℕ) (A : List ℕ) : v N A = v N (positive A) :=
  drop_zero N [] A

theorem no_moves (A : List ℕ) : v 0 A = 0 := by
  apply (grundy_mex edge (interval 0) (star A)).unique
  constructor
  · rintro ⟨T,m,_⟩
    have := allowed.mp m.2.2.1
    have := m.2.1
    omega
  · intro i h
    omega

theorem path_two_or_fewer (N : ℕ) (A : List ℕ) (h : (positive A).length ≤ 2) :
    v N A = (A.sum+1)%(N+1) := by
  rw [strip N A,← sum_positive A]
  generalize positive A = B at *
  match B with
  | [] => simpa [zero_v] using path_v N 0 0
  | [x] => simpa [zero_v] using path_v N 0 x
  | [x,y] => simpa using path_v N x y
  | _::_::_::_ => simp at h


/-- An explicitly finite test. Each tail is one of the compositions of
a number smaller than N, including the empty composition. -/
def Certificate (N : ℕ) : Prop :=
  ∀ x ≤ 2*N+1, ∀ y ≤ 2*N+1, ∀ L ∈ comps (N-1),
    v N (x::y::L) = v N (red N (x::y::L))

theorem finite_criterion (N : ℕ) : Certificate N ↔ Pure N := by
  constructor
  · intro h
    apply reduction_of_test
    intro x y L hx hy hl
    have e := h x hx y hy (positive L)
      (mem_comps (by rw [sum_positive]; omega) (pos_positive L))
    have a : red N (positive L) = positive L :=
      red_fixed (le_trans (top_sum _) (by rw [sum_positive]; omega))
    have b : red N L = L := red_fixed (le_trans (top_sum _) (by omega))
    rw [red_cons,red_cons,a] at e
    rw [red_cons,red_cons,b]
    exact (drop_zero N [x,y] L).trans
      (e.trans (drop_zero N [x%(N+1),y%(N+1)] L).symm)
  · intro h x _ y _ L _
    exact h _

end Reduction
