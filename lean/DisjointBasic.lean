import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Prime.Basic

/-! Ordered subset factorizations and towers of prime-order kernels. -/
namespace DisjointFactors
universe u
variable {G Q : Type u} [Group G] [Group Q]

def sizes (L : List (Finset G)) : List ℕ := L.map Finset.card

def Chooses (L : List (Finset G)) (xs : List G) : Prop :=
  List.Forall₂ (fun s x => x ∈ s) L xs

def Represents (L : List (Finset G)) (x : G) : Prop :=
  ∃ xs : List G, Chooses L xs ∧ xs.prod = x

def UniqueProducts (L : List (Finset G)) : Prop :=
  ∀ x : G, ∃! xs : List G, Chooses L xs ∧ xs.prod = x

def Complete (L : List (Finset G)) : Prop :=
  L.Pairwise Disjoint ∧ UniqueProducts L

theorem represents_nil (x : G) : Represents [] x ↔ x = 1 := by
  constructor
  · rintro ⟨xs, hs, hx⟩
    cases hs
    exact hx.symm
  · rintro rfl
    exact ⟨[], List.Forall₂.nil, rfl⟩

theorem represents_cons (s : Finset G) (L : List (Finset G)) (x : G) :
    Represents (s::L) x ↔ ∃ a ∈ s, ∃ y, Represents L y ∧ a*y = x := by
  constructor
  · rintro ⟨xs, hs, hx⟩
    cases hs with
    | cons ha h => exact ⟨_, ha, _, ⟨_, h, rfl⟩, hx⟩
  · rintro ⟨a, ha, y, ⟨ys, hy, rfl⟩, rfl⟩
    exact ⟨a::ys, List.Forall₂.cons ha hy, rfl⟩

/-- Every fiber has cardinality p. For p positive this is an epimorphism
whose kernel has order p. -/
def Fibers (f : G →* Q) (p : ℕ) : Prop :=
  ∀ y, ∃ t : Finset G, t.card = p ∧ ∀ x, x ∈ t ↔ f x = y

/-- A finite supersolvable group expressed by a normal series with
prime-order factors, proceeding by successive quotients. -/
inductive Supersolvable : (G : Type u) → [Group G] → [Fintype G] → Prop where
  | trivial {G : Type u} [Group G] [Fintype G] (h : Fintype.card G = 1) :
      Supersolvable G
  | step {G Q : Type u} [Group G] [Fintype G] [Group Q] [Fintype Q]
      (f : G →* Q) (p : ℕ) (hp : p.Prime) (hf : Fibers f p)
      (hq : Supersolvable Q) : Supersolvable G

/-- Before each new factor there is room for a translate avoiding the
specified number of points and all previously placed factors. -/
def Room (n : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | used, a::l => a * used < n ∧ Room n (used+a) l

end DisjointFactors
