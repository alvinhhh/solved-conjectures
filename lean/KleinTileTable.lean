import KleinTileIncidence
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Basic

/-! A binary sign pairing and a regular collection of self-dual
subspaces. The coset calculation only uses the displayed identities. -/

namespace KleinTile

variable {V I Y : Type} [AddCommGroup V] [DecidableEq V] [Fintype I]

structure Geometry (V I : Type) [AddCommGroup V] [DecidableEq V] [Fintype I] where
  eval : V → V → ℤ
  sign : ∀ s x, eval s x = 1 ∨ eval s x = -1
  origin : ∀ s, eval s 0 = 1
  sumleft : ∀ s t x, eval (s+t) x = eval s x * eval t x
  sumright : ∀ s x y, eval s (x+y) = eval s x * eval s y
  double : ∀ x : V, x+x = 0
  Z : Finset V
  nonzero : 0 ∉ Z
  block : I → Finset V
  contains : ∀ i, 0 ∈ block i
  inside : ∀ i, (block i).erase 0 ⊆ Z
  blocksum : ∀ i v, (∑ z ∈ block i, eval v z) = if v ∈ block i then 8 else 0
  all : Fintype.card I = 30
  regular : ∀ z ∈ Z, deg block z = 6

def mass (S : Finset (V × Y)) (v : V) : ℤ :=
  ∑ p ∈ S, if p.1 = v then 1 else 0

variable (P : Geometry V I) (S : Finset (V × Y))

omit [AddCommGroup V] in
theorem mass_nn (v : V) : 0 ≤ mass S v :=
  Finset.sum_nonneg (fun _ _ => by split <;> decide)

include P in
theorem reverse_eq (v z u : V) : u = v+z ↔ z = u+v := by
  constructor
  · rintro rfl
    rw [add_comm v,add_assoc,P.double,add_zero]
  · rintro rfl
    rw [add_comm u,← add_assoc,P.double,zero_add]

theorem mass_block (i : I) (v : V) :
    8 * (∑ z ∈ P.block i, mass S (v+z)) =
    ∑ z ∈ P.block i, P.eval v z * ∑ p ∈ S, P.eval p.1 z := by
  unfold mass
  rw [Finset.sum_comm,Finset.mul_sum]
  conv_rhs =>
    simp only [Finset.mul_sum,← P.sumleft]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have e : (∑ z ∈ P.block i, if p.1 = v+z then (1 : ℤ) else 0) =
      ∑ z ∈ P.block i, if z = p.1+v then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl (fun z _ => if_congr (reverse_eq P _ _ _) rfl rfl)
  rw [e,Finset.sum_ite_eq',P.blocksum,add_comm v]
  simp


end KleinTile
