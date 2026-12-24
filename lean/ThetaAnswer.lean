import ThetaResolve

namespace ThetaGap
open Finset

/-! Two sibling pairs force two landmarks. Four edges at 1 force three more. -/

private def kind : V → ℕ := ![6,6,2,6,3,3,0,0,4,5,1,1]

private theorem force {a b c : V} {p q : ℕ} (W : Finset V) (h : EdgeSet graph W)
    (hab : table a b = 1) (hac : table a c = 1) (hne : b ≠ c)
    (sep : ∀ w, min (table w a) (table w b) ≠ min (table w a) (table w c) →
      kind w = p ∨ kind w = q) : p ∈ W.image kind ∨ q ∈ W.image kind := by
  by_contra bad
  have eq : ∀ w ∈ W, min (graph.dist w a) (graph.dist w b) =
      min (graph.dist w a) (graph.dist w c) := by
    intro w hw
    simp only [metric]
    by_contra he
    rcases sep w he with e|e
    · exact bad (.inl (mem_image.mpr ⟨w,hw,e⟩))
    · exact bad (.inr (mem_image.mpr ⟨w,hw,e⟩))
  rcases h a b a c hab hac eq with hh|hh
  · exact hne hh.2
  · exact hne (hh.2.trans hh.1)

theorem edge_lower (W : Finset V) (h : EdgeSet graph W) : 5 ≤ W.card := by
  let A := W.image kind
  have h00 : 0 ∈ A ∨ 0 ∈ A := force (a := 0) (b := 6) (c := 7) W h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h11 : 1 ∈ A ∨ 1 ∈ A := force (a := 3) (b := 10) (c := 11) W h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h23 : 2 ∈ A ∨ 3 ∈ A := force (a := 1) (b := 2) (c := 5) W h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h24 : 2 ∈ A ∨ 4 ∈ A := force (a := 1) (b := 2) (c := 8) W h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h25 : 2 ∈ A ∨ 5 ∈ A := force (a := 1) (b := 2) (c := 9) W h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h34 : 3 ∈ A ∨ 4 ∈ A := force (a := 1) (b := 5) (c := 8) W h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h35 : 3 ∈ A ∨ 5 ∈ A := force (a := 1) (b := 5) (c := 9) W h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h45 : 4 ∈ A ∨ 5 ∈ A := force (a := 1) (b := 8) (c := 9) W h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  suffices 5 ≤ A.card from this.trans card_image_le
  by_cases h2 : 2 ∈ A
  · by_cases h3 : 3 ∈ A
    · rcases h45 with h4|h5
      · apply (show 5 ≤ ({0,1,2,3,4} : Finset ℕ).card by decide).trans
        apply card_le_card
        simp only [insert_subset_iff, singleton_subset_iff]
        tauto
      · apply (show 5 ≤ ({0,1,2,3,5} : Finset ℕ).card by decide).trans
        apply card_le_card
        simp only [insert_subset_iff, singleton_subset_iff]
        tauto
    · apply (show 5 ≤ ({0,1,2,4,5} : Finset ℕ).card by decide).trans
      apply card_le_card
      simp only [insert_subset_iff, singleton_subset_iff]
      tauto
  · apply (show 5 ≤ ({0,1,3,4,5} : Finset ℕ).card by decide).trans
    apply card_le_card
    simp only [insert_subset_iff, singleton_subset_iff]
    tauto

/-- The first six vertices induce a graph of minimum degree at least two.
Every remaining vertex has exactly one neighbor, in that induced graph. -/
def Core (G : SimpleGraph V) : Prop :=
  (∀ x : V, x.val < 6 → ∃ y z : V, y.val < 6 ∧ z.val < 6 ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj x z) ∧
  (∀ x : V, 6 ≤ x.val → ∃ y : V, y.val < 6 ∧ ∀ z, G.Adj x z ↔ z = y)

theorem core : Core graph := by
  change (∀ x : V, x.val < 6 → ∃ y z : V, y.val < 6 ∧ z.val < 6 ∧ y ≠ z ∧
    table x y = 1 ∧ table x z = 1) ∧
    (∀ x : V, 6 ≤ x.val → ∃ y : V, y.val < 6 ∧ ∀ z, table x z = 1 ↔ z = y)
  decide +kernel

/-- The connected graph with the listed edges has a theta core and a gap of two. -/
theorem further_question :
    graph.Connected ∧ (∀ x y, graph.Adj x y ↔ ∃ e, ends e = (x,y) ∨ ends e = (y,x)) ∧
    Core graph ∧ MinimumSize (VertexSet graph) 3 ∧ MinimumSize (EdgeSet graph) 5 :=
  ⟨connected, edges, core, ⟨⟨vSet,vertex_upper,by decide +kernel⟩,vertex_lower⟩,
    ⟨⟨eSet,edge_upper,by decide +kernel⟩,edge_lower⟩⟩

end ThetaGap

#print axioms ThetaGap.edge_lower
#print axioms ThetaGap.Core
#print axioms ThetaGap.core
#print axioms ThetaGap.further_question
