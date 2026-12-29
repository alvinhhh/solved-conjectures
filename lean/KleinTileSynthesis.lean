import KleinTileEdges
import KleinTileMatrix
import Mathlib.Data.Finset.Prod

/-! Every translate of the circuit gives a spectrum. We state the
small character identities used for this converse explicitly. -/

namespace KleinTile

variable {V I Y : Type} [AddCommGroup V] [DecidableEq V] [Fintype I] [Fintype Y]
    {P : Geometry V I} {A : Stack P Y} {K : Circuit P}

structure Standard (K : Circuit P) (A : Stack P Y) : Prop where
  no_edge : ∀ x ∈ K.C, ∀ y ∈ K.C, x+y ∉ P.Z
  zero_sum : ∀ z ∈ P.Z, (∑ x ∈ K.C, P.eval x z) = 0
  closed : ∀ i, ∀ u ∈ P.block i, ∀ w ∈ P.block i, u+w ∈ P.block i
  across : ∀ y t, y ≠ t → (∑ s, A.vert s y * A.vert s t) = 0
  down : ∀ s t, s ≠ t → (∑ y, A.vert s y * A.vert t y) = 0

variable (h : Standard K A)

theorem Geometry.ne_zero_sum (x y : V) (e : x ≠ y) (P : Geometry V I) : x+y ≠ 0 := by
  intro z
  exact e (add_left_cancel ((P.double x).trans z.symm))

theorem Geometry.zero_left (P : Geometry V I) (v : V) : P.eval 0 v = 1 := by
  have e := P.sumleft 0 0 v
  rw [zero_add] at e
  rcases P.sign 0 v with u|u
  · exact u
  · rw [u] at e
    contradiction

include h in
theorem Standard.translated_zero (a z : V) (hz : z ∈ P.Z) :
    (∑ x ∈ K.star a, P.eval x z) = 0 := by
  rw [Circuit.star,Finset.sum_image]
  · simp only [P.sumleft,← Finset.mul_sum,h.zero_sum z hz,mul_zero]
  · exact fun _ _ _ _ e => add_left_cancel e

include h in
theorem Standard.translated_edge (a : V) {x y : V} (hx : x ∈ K.star a)
    (hy : y ∈ K.star a) : x+y ∉ P.Z := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
  rw [add_add_add_comm,P.double,zero_add]
  exact h.no_edge r hr s hs

include h in
theorem Standard.sum_columns (a : V) (p q : V × Y) (hp : p.1 ∈ K.star a)
    (hq : q.1 ∈ K.star a) (ne : p ≠ q) :
    (∑ y, ∑ u ∈ P.block (A.layer y), A.entry p y u * A.entry q y u) = 0 := by
  simp only [A.block_product]
  by_cases e : p.1 = q.1
  · have n : p.2 ≠ q.2 := fun eq => ne (Prod.ext e eq)
    simp only [Stack.factor,e,P.double,P.contains,ite_true,P.zero_left,one_mul,
      ← Finset.sum_mul,h.down _ _ n,zero_mul]
  · apply Finset.sum_eq_zero
    intro y _
    apply ite_eq_right
    intro hz
    exact h.translated_edge a hp hq
      (P.inside _ (Finset.mem_erase.mpr ⟨P.ne_zero_sum _ _ e,hz⟩))


end KleinTile
