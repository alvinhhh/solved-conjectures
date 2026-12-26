import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Bounds.Defs

/-! Finite labeled graphs with stars of two leaves and triangles as targets. -/

namespace StarRamsey

/-- Adjacency on the vertices 0 through n − 1. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

def IsSimple {n : ℕ} (G : Graph n) : Prop :=
  ∀ x y, G x y → x ≠ y ∧ G y x

def complete (n : ℕ) : Graph n := fun x y => decide (x ≠ y)

/-- Count each undirected edge once, with the smaller endpoint first. -/
def edgeCount {n : ℕ} (G : Graph n) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ G e.1 e.2).card

/-- Only the values on edges matter. The two orientations must agree. -/
def IsColoring {n k : ℕ} (G : Graph n) (c : Fin n → Fin n → Fin k) : Prop :=
  ∀ x y, G x y → c x y = c y x

/-- The first s colors target a two-leaf star, the last t colors a triangle.
The copies are not required to be induced. In a simple graph, adjacency
already separates the endpoints of every edge. -/
def HasTarget {n : ℕ} (s t : ℕ) (G : Graph n) (c : Fin n → Fin n → Fin (s + t)) : Prop :=
  (∃ v x y, G v x ∧ G v y ∧ x ≠ y ∧ (c v x).val < s ∧ c v x = c v y) ∨
  (∃ v x y, G v x ∧ G v y ∧ G x y ∧ s ≤ (c v x).val ∧ c v x = c v y ∧ c v x = c x y)

def Forces {n : ℕ} (s t : ℕ) (G : Graph n) : Prop :=
  ∀ c : Fin n → Fin n → Fin (s + t), IsColoring G c → HasTarget s t G c

def IsRamseyOrder (s t n : ℕ) : Prop :=
  IsLeast {k | Forces s t (complete k)} n

/-- The minimum over simple forcing graphs on exactly the Ramsey order. -/
def IsRestrictedSize (s t n m : ℕ) : Prop :=
  IsRamseyOrder s t n ∧
  IsLeast {e | ∃ G : Graph n, IsSimple G ∧ edgeCount G = e ∧ Forces s t G} m

/-- Each four-vertex block keeps its two diagonals. All edges between
blocks survive, with vertex 8 in a singleton block. -/
def host : Graph 9 := fun x y =>
  decide (x ≠ y ∧ (x.val / 4 ≠ y.val / 4 ∨ x.val % 2 = y.val % 2))

theorem host_simple : IsSimple host := by
  intro x y h
  simp only [host, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, h.1.symm, h.2.imp Ne.symm Eq.symm⟩

/-- In increasing endpoint order, the complete list of deleted edges is
the union of 0–1–2–3–0 and 4–5–6–7–4. -/
theorem host_deleted : ∀ x y : Fin 9, x < y →
    (host x y = false ↔ (x, y) ∈
      ([(0,1), (1,2), (2,3), (0,3), (4,5), (5,6), (6,7), (4,7)] :
        List (Fin 9 × Fin 9))) := by
  decide

theorem host_edge_count : edgeCount host = 28 := by
  decide

#print axioms host_simple
#print axioms host_deleted
#print axioms host_edge_count

end StarRamsey
