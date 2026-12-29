import CubeLayerPairs
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The complement is chordal if it admits a perfect elimination order.
Ranks may have gaps. All graphs in a cover are spanning, and they may overlap. -/
namespace CubeLayer
open Finset
variable {n r : ℕ} {C : Type}
def CoChordal {α : Type} (F : α → α → Prop) : Prop :=
  ∃ rank : α → ℕ, Function.Injective rank ∧
    ∀ x y z, rank x < rank y → rank x < rank z → ¬F x y → ¬F x z → ¬F y z

structure Cover (r : ℕ) (E : Edges n C) : Prop where
  symm : ∀ c x y, E c x y → E c y x
  co : ∀ c, CoChordal (E c)
  edges : ∀ x y, (∃ c, E c x y) ↔ r < hamming x y

def Center (F : Vertex n → Vertex n → Prop) (i : Fin n) (x : Vertex n) : Prop :=
  ∀ y z, y i = x i → z i = x i → F y z → F x y ∨ F x z

def Owns (E : Edges n C) (i : Fin n) (c : C) (x : Vertex n) : Prop :=
  E c x (antipode x i)

def Near (i : Fin n) (x y : Vertex n) : Prop :=
  y = x ∨ y = antipode x i ∨ ∃ k, k ≠ i ∧ (y = flip x k ∨ y = mate x i k)

def OnLayer (i : Fin n) (b : Bool) : Finset (Vertex n) :=
  univ.filter fun x => x i = b

def OnFace (i j : Fin n) (b d : Bool) : Finset (Vertex n) :=
  univ.filter fun x => x i = b ∧ x j = d

def Exclusive (R : LayerMarks n C) : Prop :=
  ∀ i x c d, R i c x → R i d x → c = d

def Chosen (E : Edges n C) (R : LayerMarks n C) : Prop :=
  ∀ (i : Fin n) (b : Bool) (c : C), ∃ u v : Vertex n,
    u i = b ∧ v i = b ∧ E c u v ∧ Center (E c) i u ∧ Center (E c) i v ∧
    ∀ y, y i = b → (R i c y ↔ y = u ∨ y = v)

def Double (R : LayerMarks n C) (i : Fin n) (x : Vertex n) : Prop :=
  i ∈ marked R x ∧ i ∈ marked R (antipode x i)

def EmptyPair (R : LayerMarks n C) (i : Fin n) (x : Vertex n) : Prop :=
  i ∉ marked R x ∧ i ∉ marked R (antipode x i)

def SingleLayer (R : LayerMarks n C) (i : Fin n) (b : Bool) : Prop :=
  ∀ x : Vertex n, x i = b → (i ∈ marked R (antipode x i) ↔ i ∉ marked R x)

def OneChange (R : LayerMarks n C) (i : Fin n) (b : Bool) : Prop :=
  ∀ x : Vertex n, x i = b → ∃! k, k ≠ i ∧ (i ∈ marked R (flip x k) ↔ i ∉ marked R x)

end CubeLayer
