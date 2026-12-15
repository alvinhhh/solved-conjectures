import ChipWord

open Finset
namespace PriorityChip

variable {V : Type*} [Fintype V] [LinearOrder V] (A : V → V → ℕ)

/-- Compare each earlier-priority pile immediately before a prescribed firing
with its own threshold and with each of its own firing cuts. -/
def Test (n : ℕ) (w : ℕ → V) : Prop :=
  Closed A n w ∧ ∀ t, t < n → ∀ v, v < w t →
    change A w t v < degree A v ∧
    ∀ s, s < n → w s = v → change A w t v < change A w s v

def demands (n : ℕ) (w : ℕ → V) (v : V) : Finset ℤ :=
  insert 0 (((range n).filter fun s => w s = v).image fun s => degree A v - change A w s v)

def minimum (n : ℕ) (w : ℕ → V) (v : V) : ℤ :=
  (demands A n w v).max' (by exact ⟨0, mem_insert_self _ _⟩)

theorem min_le (n : ℕ) (w : ℕ → V) (x : V → ℤ) (h : Admissible A n w x) (v : V) :
    minimum A n w v ≤ x v := by
  apply Finset.max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl | him
  · exact h.1 v
  obtain ⟨t,ht,rfl⟩ := mem_image.mp him
  obtain ⟨lt,rfl⟩ := mem_filter.mp ht
  have := h.2.1 t (mem_range.mp lt)
  omega

theorem necessary (n : ℕ) (w : ℕ → V) (x : V → ℤ) (h : Orbit A n w x) : Test A n w := by
  obtain ⟨closed,hx,hl,he⟩ := (all_starts A n w x).mp h
  refine ⟨closed,?_⟩
  intro t ht v hv
  have := he t ht v hv
  constructor
  · have := hx v
    omega
  · intro s hs hs'
    have h' := hl s hs
    rw [hs'] at h'
    omega

theorem realize (n : ℕ) (w : ℕ → V) (h : Test A n w) :
    Orbit A n w (minimum A n w) := by
  apply (all_starts A n w _).mpr
  refine ⟨h.1,?_,?_,?_⟩
  · intro v
    exact (demands A n w v).le_max' 0 (mem_insert_self _ _)
  · intro t ht
    have hm : degree A (w t) - change A w t (w t) ≤ minimum A n w (w t) :=
      (demands A n w (w t)).le_max' _ (mem_insert_of_mem
        (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,rfl⟩,rfl⟩))
    omega
  · intro t ht v hv
    obtain ⟨hlt,hs⟩ := h.2 t ht v hv
    have hm : minimum A n w v ∈ demands A n w v := max'_mem _ _
    rcases mem_insert.mp hm with h₀ | him
    · omega
    obtain ⟨s,hmem,eq⟩ := mem_image.mp him
    obtain ⟨lt,hs'⟩ := mem_filter.mp hmem
    have := hs s (mem_range.mp lt) hs'
    omega

theorem word_iff (n : ℕ) (w : ℕ → V) :
    (∃ x, Orbit A n w x) ↔ Test A n w :=
  ⟨fun ⟨x,hx⟩ => necessary A n w x hx,fun h => ⟨_,realize A n w h⟩⟩

def turn (n : ℕ) (w : ℕ → V) (r t : ℕ) := w ((r+t)%n)

/-- Occurrence up to cyclic rotation, with no starting piles among the
quantifiers of the test. -/
theorem cyclic_word (n : ℕ) (w : ℕ → V) :
    (∃ r < n, ∃ x, Orbit A n (turn n w r) x) ↔ ∃ r < n, Test A n (turn n w r) := by
  simp only [word_iff]

end PriorityChip

#print axioms PriorityChip.Test
#print axioms PriorityChip.demands
#print axioms PriorityChip.minimum
#print axioms PriorityChip.min_le
#print axioms PriorityChip.necessary
#print axioms PriorityChip.realize
#print axioms PriorityChip.word_iff
#print axioms PriorityChip.turn
#print axioms PriorityChip.cyclic_word
