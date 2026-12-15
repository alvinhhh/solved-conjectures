import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.Nodup

noncomputable section
namespace OrderCover
open Finset
variable {α : Type*} [DecidableEq α]

abbrev Edge (α : Type*) := List α × α

def move (v : List α) (x : α) := x :: v.erase x

def finish (v : List α) (w : List α) := w.foldl move v

def trace (v : List α) : List α → Finset (Edge α)
  | [] => ∅
  | x :: xs => insert (v,x) (trace (move v x) xs)

theorem trace_bound (v w : List α) : (trace v w).card ≤ w.length := by
  induction w generalizing v with
  | nil => simp [trace]
  | cons x xs ih =>
    rw [trace,List.length_cons]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

theorem trace_append (v w z : List α) :
    trace v (w ++ z) = trace v w ∪ trace (finish v w) z := by
  induction w generalizing v with
  | nil => simp [trace,finish]
  | cons x xs ih =>
    simp only [List.cons_append,trace,ih,insert_union]
    rfl

/-- The required initial labels are all distinct and the last move is x. -/
def serves (E : Finset (Edge α)) (S : Finset α) (x : α) :=
  ∃ v w : List α, w.Nodup ∧ w.toFinset = S ∧ trace v (w ++ [x]) ⊆ E

def fan (v : List α) (A : Finset α) : Finset (Edge α) := A.image (fun x => (v,x))

def branch (v : List α) (U B R : Finset α) :=
  trace v R.toList ∪ fan (finish v R.toList) (U \ (B ∪ R))

def row (seed core : List α) (U B T : Finset α) :=
  trace seed core.reverse ∪ T.powerset.biUnion (branch (finish seed core.reverse) U B)

theorem row_serves (seed pre rest : List α) (U B T R : Finset α) (x : α)
    (distinct : pre.Nodup) (apart : ∀ y ∈ pre, y ∉ R)
    (hB : B ⊆ pre.toFinset) (hR : R ⊆ T)
    (hx : x ∈ U) (out : x ∉ pre.toFinset ∪ R) :
    serves (row seed (pre ++ rest) U B T) (pre.toFinset ∪ R) x := by
  let v := finish seed rest.reverse
  have sub : trace v pre.reverse ⊆ trace seed (pre ++ rest).reverse := by
    rw [List.reverse_append,trace_append]
    exact subset_union_right
  have eq : finish seed (pre ++ rest).reverse = finish v pre.reverse := by
    simp [finish,v,List.reverse_append]
  have hair : x ∈ U \ (B ∪ R) := mem_sdiff.mpr
    ⟨hx,fun e => out (union_subset_union hB (Subset.rfl : R ⊆ R) e)⟩
  refine ⟨v,pre.reverse ++ R.toList,?_,by simp,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_reverse.mpr distinct,nodup_toList _,?_⟩
    intro y hy z hr e
    subst z
    exact apart y (List.mem_reverse.mp hy) (mem_toList.mp hr)
  rw [List.append_assoc, trace_append, trace_append, row, eq]
  apply union_subset_union sub
  refine Subset.trans (s₂ := branch (finish v pre.reverse) U B R) ?_
    (subset_biUnion_of_mem _ (mem_powerset.mpr hR))
  unfold branch
  apply union_subset_union Subset.rfl
  simp only [trace,insert_empty_eq]
  exact singleton_subset_iff.mpr (mem_image_of_mem _ hair)

end OrderCover

#print axioms OrderCover.Edge
#print axioms OrderCover.move
#print axioms OrderCover.finish
#print axioms OrderCover.trace
#print axioms OrderCover.trace_bound
#print axioms OrderCover.trace_append
#print axioms OrderCover.serves
#print axioms OrderCover.fan
#print axioms OrderCover.branch
#print axioms OrderCover.row
#print axioms OrderCover.row_serves
