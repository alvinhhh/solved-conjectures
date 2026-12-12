import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Lattice.Fold

/-! Graph objective and canonical scores. -/

section
/-! Degree and eccentricity data for a tree with a chosen diameter. -/

namespace TreeIndex
open Finset SimpleGraph

/-- The column is the position on the diameter, the level is the distance to it,
and the count is the number of children lying one level farther from it. -/
structure Profile (V : Type*) where
  D : ℕ
  i : V → ℕ
  t : V → ℕ
  c : V → ℕ

namespace Profile
variable {V : Type*} (P : Profile V)

def left (x : V) := P.i x + P.t x
def right (x : V) := P.D - P.i x + P.t x
def ecc (x : V) := max (P.left x) (P.right x)
def deg (x : V) := (if P.t x = 0 ∧ 0 < P.i x ∧ P.i x < P.D then 2 else 1) + P.c x

/-- Geometric constraints on the columns and their bottom row. -/
structure Shape (s : ℕ → V) : Prop where
  pos : 0 < P.D
  base : ∀ j, j ≤ P.D → P.i (s j) = j ∧ P.t (s j) = 0
  unique : ∀ x, P.t x = 0 → x = s (P.i x)
  bounds : ∀ x, P.t x ≤ P.i x ∧ P.i x + P.t x ≤ P.D

/-- A parent function directed towards the left endpoint of the diameter. -/
structure Route (s : ℕ → V) (p : V → V) : Prop where
  path : ∀ x, P.t x = 0 → p x = s (P.i x - 1)
  branch : ∀ x, P.t x ≠ 0 → P.i (p x) = P.i x ∧ P.t (p x) + 1 = P.t x

variable [Fintype V]

def cell (j k : ℕ) := univ.filter fun x => P.i x = j ∧ P.t x = k

def Balanced : Prop := ∀ j k : ℕ, ∑ x ∈ P.cell j k, P.c x = (P.cell j (k+1)).card

def Fits (Δ : ℕ) : Prop :=
  (∃ s, P.Shape s) ∧ P.Balanced ∧ (∀ x, P.deg x ≤ Δ) ∧ ∃ x, P.deg x = Δ

variable [DecidableEq V]

def Counts (p : V → V) : Prop :=
  ∀ x, (univ.filter fun y => P.t y ≠ 0 ∧ p y = x).card = P.c x

end Profile
end TreeIndex
end

section
/-! The inverse connective eccentricity index on a canonical caterpillar.
Here N is the order minus one, c is the maximum degree minus two, and K
counts leaves outside a chosen diameter. -/
namespace InverseIndex

def gain (k : ℕ) : ℚ := (k : ℚ) + 1 / ((k : ℚ) + 2) - 1/2
def stagger (q : ℕ) : ℕ := (q+1)^2 / 4
def nextSlot (q : ℕ) : ℕ := q/2 + 1
def pathScore (D : ℕ) : ℚ := 3 * (D : ℚ)^2 / 8 + 3 * (D : ℚ) / 2 + ((D % 2 : ℕ) : ℚ) / 8
def blockScore (N c q r : ℕ) : ℚ :=
  let K := q*c+r
  let D := N-K
  pathScore D + (K : ℚ) + gain c * ((q : ℚ) * (D : ℚ) - (stagger q : ℚ)) +
    gain r * ((D : ℚ) - (nextSlot q : ℚ))
def score (N c K : ℕ) : ℚ := blockScore N c (K / c) (K % c)
def cap (N c : ℕ) := c * (N-1) / (c+1)
def feasible (N c K : ℕ) : Prop := c ≤ K ∧ K ≤ cap N c
def best (N c K : ℕ) : Prop := feasible N c K ∧ ∀ J, feasible N c J → score N c J ≤ score N c K

def slope (c : ℕ) : ℚ := 1 - 1 / (2 * ((c : ℚ)+2))
def curvature (c : ℕ) : ℚ := slope c * (1 + 1 / (4*(c : ℚ))) - 3/8
def linear (N c : ℕ) : ℚ := slope c * ((N : ℚ) - 1/2) - 3*(N : ℚ)/4 - 1/2
def envelope (N c K : ℕ) : ℚ :=
  3*(N : ℚ)^2/8 + 3*(N : ℚ)/2 + linear N c * (K : ℚ) - curvature c * (K : ℚ)^2

end InverseIndex
end

section
/-! The graph objective and the canonical order of the internal vertices
of a diameter, from the two ends inwards. -/
namespace InverseIndex
open SimpleGraph Finset

variable {V : Type*} [Fintype V]

noncomputable def valence (G : SimpleGraph V) (x : V) : ℕ := by
  classical
  exact G.degree x

noncomputable def eccentricity (G : SimpleGraph V) (x : V) := univ.sup (G.dist x)
noncomputable def diameter (G : SimpleGraph V) := univ.sup (eccentricity G)

noncomputable def index (G : SimpleGraph V) : ℚ :=
  ∑ x, (eccentricity G x : ℚ) / (valence G x : ℚ)

def TreeAt (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  G.IsTree ∧ (∀ x, valence G x ≤ Δ) ∧ ∃ x, valence G x = Δ

def Winner (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  TreeAt G Δ ∧ ∀ H : SimpleGraph V, TreeAt H Δ → index H ≤ index G

def DataOf (G : SimpleGraph V) (P : TreeIndex.Profile V) : Prop :=
  diameter G = P.D ∧ (∀ x, valence G x = P.deg x) ∧ (∀ x, eccentricity G x = P.ecc x)

def Caterpillar (P : TreeIndex.Profile V) : Prop := ∀ x, P.t x ≤ 1

def posAt (D j : ℕ) : ℕ := if j % 2 = 0 then j/2+1 else D-(j/2+1)
def fill (c K j : ℕ) : ℕ := min c (K-j*c)
def weight (D j : ℕ) : ℚ := (D : ℚ) - (nextSlot j : ℚ)
def extra (D : ℕ) (k : ℕ → ℕ) : ℚ :=
  ∑ j ∈ range (D-1), gain (k j) * weight D j
def Admissible (D c K : ℕ) (k : ℕ → ℕ) : Prop :=
  (∀ j ∈ range (D-1), k j ≤ c) ∧ (∑ j ∈ range (D-1), k j) = K ∧
  ∃ j ∈ range (D-1), k j = c
end InverseIndex
end
