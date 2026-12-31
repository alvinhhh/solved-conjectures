import ClawFamily

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

/-- A finite simple graph is specified by its open neighborhoods. -/
structure Graph (V : Type*) where
  N : V → Finset V
  loop : ∀ v, v ∉ N v
  symm : ∀ v w, w ∈ N v → v ∈ N w

variable {V : Type*}

def Graph.Independent (G : Graph V) (s : Finset V) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, w ∉ G.N v

def Graph.Bounded (G : Graph V) (k : ℕ) : Prop := ∀ v, #(G.N v) ≤ k

/-- The sets with no independent n-subset. -/
def Graph.complex [Fintype V] (G : Graph V) (n : ℕ) : Family V :=
  univ.filter fun s ↦ ¬∃ b ⊆ s, #b = n ∧ G.Independent b

def link [Fintype V] (K : Family V) (A : Finset V) : Family V :=
  univ.filter fun u ↦ Disjoint u A ∧ u ∪ A ∈ K

variable [Fintype V] {G : Graph V} {n : ℕ} {u A : Finset V} {K : Family V}

theorem mem_complex : u ∈ G.complex n ↔ ¬∃ b ⊆ u, #b = n ∧ G.Independent b := by
  simp only [Graph.complex,mem_filter,mem_univ,true_and]

theorem mem_link : u ∈ link K A ↔ Disjoint u A ∧ u ∪ A ∈ K := by
  simp only [link,mem_filter,mem_univ,true_and]

theorem complex_closed (G : Graph V) (n : ℕ) : DownClosed (G.complex n) := by
  intro s hs u h
  rw [mem_complex] at hs ⊢
  rintro ⟨b,hb,card,ind⟩
  exact hs ⟨b,hb.trans h,card,ind⟩

theorem link_closed (h : DownClosed K) (A : Finset V) : DownClosed (link K A) := by
  intro s hs u us
  obtain ⟨d,hk⟩ := mem_link.mp hs
  exact mem_link.mpr ⟨d.mono_left us,h _ hk _ (union_subset_union us Subset.rfl)⟩


end ClawStars
end
