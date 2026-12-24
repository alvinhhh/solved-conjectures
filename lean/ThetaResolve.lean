import ThetaMetric
import Mathlib.Data.Finset.Card

namespace ThetaGap
open Finset

def VertexSet {α : Type*} (G : SimpleGraph α) (W : Finset α) : Prop :=
  ∀ a b, a ≠ b → ∃ w ∈ W, G.dist w a ≠ G.dist w b

def EdgeSet {α : Type*} (G : SimpleGraph α) (W : Finset α) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj c d →
    (∀ w ∈ W, min (G.dist w a) (G.dist w b) = min (G.dist w c) (G.dist w d)) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def MinimumSize {α : Type*} (p : Finset α → Prop) (n : ℕ) : Prop :=
  (∃ W, p W ∧ W.card ≤ n) ∧ ∀ W, p W → n ≤ W.card

def vSet : Finset V := {6,8,10}
def eSet : Finset V := {2,4,6,8,10}

private theorem vertexTest :
    ∀ a b, a ≠ b → ∃ w ∈ vSet, table w a ≠ table w b := by decide +kernel

theorem vertex_upper : VertexSet graph vSet := by
  simpa only [VertexSet, metric] using vertexTest

def entry (w : V) (e : Fin 13) := min (table w (ends e).1) (table w (ends e).2)

private theorem edgeTest : ∀ i j, i ≠ j → ∃ w ∈ eSet, entry w i ≠ entry w j := by
  decide +kernel

private theorem entry_eq {i : Fin 13} {a b : V}
    (h : ends i = (a,b) ∨ ends i = (b,a)) (w : V) :
    entry w i = min (graph.dist w a) (graph.dist w b) := by
  rcases h with h|h <;> simp [entry, h, metric, min_comm]

theorem edge_upper : EdgeSet graph eSet := by
  intro a b c d hab hcd eq
  obtain ⟨i,hi⟩ := (edges _ _).mp hab
  obtain ⟨j,hj⟩ := (edges _ _).mp hcd
  have he : i = j := by
    by_contra h
    obtain ⟨w,hw,ne⟩ := edgeTest i j h
    exact ne (by rw [entry_eq hi,entry_eq hj,eq w hw])
  subst j
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    have h := hi.symm.trans hj <;> simp only [Prod.mk.injEq] at h <;> grind

private def twins : Fin 3 → V × V := ![(6,7),(8,9),(10,11)]
private def group (x : V) : ℕ := (x.val - 6) / 2

private theorem leaf_test : ∀ j (w : V),
    table w (twins j).1 ≠ table w (twins j).2 → group w = j.val := by decide +kernel

theorem vertex_lower (W : Finset V) (h : VertexSet graph W) : 3 ≤ W.card := by
  have hsub : range 3 ⊆ W.image group := by
    intro i hi
    let j : Fin 3 := ⟨i,mem_range.mp hi⟩
    have ne := (by decide +kernel : ∀ r, (twins r).1 ≠ (twins r).2) j
    obtain ⟨w,hw,hd⟩ := h _ _ ne
    rw [metric, metric] at hd
    exact mem_image.mpr ⟨w, hw, leaf_test j w hd⟩
  simpa only [card_range] using (card_le_card hsub).trans card_image_le

end ThetaGap

#print axioms ThetaGap.VertexSet
#print axioms ThetaGap.EdgeSet
#print axioms ThetaGap.MinimumSize
#print axioms ThetaGap.vSet
#print axioms ThetaGap.eSet
#print axioms ThetaGap.vertex_upper
#print axioms ThetaGap.entry
#print axioms ThetaGap.edge_upper
#print axioms ThetaGap.vertex_lower
