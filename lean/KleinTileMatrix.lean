import KleinTileTable

/-! Sign matrices on affine layers, with frequencies indexed by pairs.
Layer points are indexed by their offsets within the direction space. -/

namespace KleinTile

variable {V I Y : Type} [AddCommGroup V] [DecidableEq V] [Fintype I] [Fintype Y]

structure Stack (P : Geometry V I) (Y : Type) [Fintype Y] where
  vert : Y → Y → ℤ
  signs : ∀ t y, vert t y = 1 ∨ vert t y = -1
  layer : Y → I
  base : Y → V
  cover : ∀ z ∈ P.Z, ∃ y, z ∈ P.block (layer y)
  eight : Fintype.card Y = 8

variable {P : Geometry V I} (A : Stack P Y)

def Stack.entry (p : V × Y) (y : Y) (u : V) : ℤ :=
  P.eval p.1 (A.base y + u) * A.vert p.2 y

structure Orthogonal (S : Finset (V × Y)) : Prop where
  size : S.card = 64
  rows : ∀ y u, u ∈ P.block (A.layer y) → ∀ y' u', u' ∈ P.block (A.layer y') →
    (y ≠ y' ∨ u ≠ u') → (∑ p ∈ S, A.entry p y u * A.entry p y' u') = 0
  columns : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    (∑ y, ∑ u ∈ P.block (A.layer y), A.entry p y u * A.entry q y u) = 0

theorem Stack.entry_difference (p : V × Y) (y : Y) (z : V) :
    A.entry p y 0 * A.entry p y z = P.eval p.1 z := by
  rw [Stack.entry,Stack.entry,add_zero,P.sumright]
  rcases P.sign p.1 (A.base y) with h|h <;> rcases A.signs p.2 y with g|g <;>
    simp [h,g]

def Stack.factor (p q : V × Y) (y : Y) : ℤ :=
  P.eval (p.1+q.1) (A.base y) * (A.vert p.2 y * A.vert q.2 y)

theorem Stack.factor_ne (p q : V × Y) (y : Y) : A.factor p q y ≠ 0 := by
  unfold Stack.factor
  rcases P.sign (p.1+q.1) (A.base y) with h|h <;>
    rcases A.signs p.2 y with i|i <;> rcases A.signs q.2 y with j|j <;>
    simp [h,i,j]

theorem Stack.row_product (p q : V × Y) (y : Y) (u : V) :
    A.entry p y u * A.entry q y u = A.factor p q y * P.eval (p.1+q.1) u := by
  rw [Stack.entry,Stack.entry,mul_mul_mul_comm,← P.sumleft,P.sumright,
      Stack.factor,mul_right_comm]

theorem Stack.block_product (p q : V × Y) (y : Y) :
    (∑ u ∈ P.block (A.layer y), A.entry p y u * A.entry q y u) =
    if p.1+q.1 ∈ P.block (A.layer y) then A.factor p q y * 8 else 0 := by
  simp only [A.row_product,← Finset.mul_sum,P.blocksum,mul_ite,mul_zero]


end KleinTile
