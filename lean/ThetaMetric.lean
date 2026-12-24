import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-! The three paths are 01, 021 and 03451. Each of 0, 1, 3 has two leaves. -/
namespace ThetaGap
open SimpleGraph

abbrev V := Fin 12

def ends : Fin 13 → V × V :=
  ![(0,1), (0,2), (2,1), (0,3), (3,4), (4,5), (5,1), (0,6), (0,7), (1,8), (1,9), (3,10), (3,11)]

def table : V → V → ℕ :=
  ![![0,1,1,1,2,2,1,1,2,2,2,2],
    ![1,0,1,2,2,1,2,2,1,1,3,3],
    ![1,1,0,2,3,2,2,2,2,2,3,3],
    ![1,2,2,0,1,2,2,2,3,3,1,1],
    ![2,2,3,1,0,1,3,3,3,3,2,2],
    ![2,1,2,2,1,0,3,3,2,2,3,3],
    ![1,2,2,2,3,3,0,2,3,3,3,3],
    ![1,2,2,2,3,3,2,0,3,3,3,3],
    ![2,1,2,3,3,2,3,3,0,2,4,4],
    ![2,1,2,3,3,2,3,3,2,0,4,4],
    ![2,3,3,1,2,3,3,3,4,4,0,2],
    ![2,3,3,1,2,3,3,3,4,4,2,0]]

set_option maxHeartbeats 3000000

private theorem symmetric : ∀ x y, table x y = table y x := by decide +kernel
private theorem diagonal : ∀ x, table x x = 0 := by decide +kernel

def graph : SimpleGraph V where
  Adj x y := table x y = 1
  symm := ⟨fun x y h => (symmetric y x).trans h⟩
  loopless := ⟨fun x h => Nat.zero_ne_one ((diagonal x).symm.trans h)⟩

theorem edges (x y : V) :
    graph.Adj x y ↔ ∃ e, ends e = (x,y) ∨ ends e = (y,x) := by
  exact (by decide +kernel : ∀ x y, table x y = 1 ↔
    ∃ e, ends e = (x,y) ∨ ends e = (y,x)) x y

private theorem step : ∀ x y, x = y ∨
    ∃ z, table x z = 1 ∧ table x y = table z y + 1 := by decide +kernel

private theorem lower : ∀ x z, table x z = 1 → ∀ y, table x y ≤ table z y + 1 := by
  decide +kernel

private theorem realize (x y : V) :
    ∃ p : graph.Walk x y, p.length = table x y := by
  generalize h : table x y = n
  induction n generalizing x with
  | zero =>
    rcases step x y with rfl | ⟨z,_,h'⟩
    · exact ⟨.nil, rfl⟩
    · omega
  | succ n ih =>
    rcases step x y with rfl | ⟨z,hz,h'⟩
    · rw [diagonal] at h
      omega
    obtain ⟨p,hp⟩ := ih z (by omega)
    have ha : graph.Adj x z := hz
    exact ⟨.cons ha p, congrArg Nat.succ hp⟩

theorem connected : graph.Connected := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨p,_⟩ := realize x y
  exact ⟨p⟩

private theorem cost {x y : V} (p : graph.Walk x y) : table x y ≤ p.length := by
  induction p with
  | nil => simp [diagonal]
  | @cons u v w h p ih =>
    exact (lower u v h w).trans (Nat.add_le_add_right ih 1)

theorem metric (x y : V) : graph.dist x y = table x y := by
  obtain ⟨p,hp⟩ := realize x y
  obtain ⟨q,hq⟩ := connected.exists_walk_length_eq_dist x y
  exact le_antisymm ((dist_le p).trans_eq hp) ((cost q).trans_eq hq)

end ThetaGap

#print axioms ThetaGap.V
#print axioms ThetaGap.ends
#print axioms ThetaGap.table
#print axioms ThetaGap.graph
#print axioms ThetaGap.edges
#print axioms ThetaGap.connected
#print axioms ThetaGap.metric
