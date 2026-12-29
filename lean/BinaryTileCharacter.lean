import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Basic

/-! Finite sign characters and exact integral Fourier identities.
The points are indexed, so the formulas also apply with repetitions. -/

namespace BinaryTile

variable {V W I : Type} [AddCommGroup V] [Fintype V] [Fintype W] [Zero W]
    [Fintype I] [DecidableEq V]

structure Table (V W : Type) [AddCommGroup V] [Fintype V] [Fintype W] [Zero W]
    [DecidableEq V] where
  eval : W → V → ℤ
  sign : ∀ s x, eval s x = 1 ∨ eval s x = -1
  unit : ∀ x, eval 0 x = 1
  origin : ∀ s, eval s 0 = 1
  mult : ∀ s x y, eval s (x+y) = eval s x * eval s y
  orth : ∀ x, ∑ s, eval s x = if x = 0 then (Fintype.card V : ℤ) else 0
  double : ∀ x : V, x+x = 0

def hits (a : I → V) (v : V) : ℤ := ∑ i, if a i = v then 1 else 0

def pairs (a : I → V) (v : V) : ℤ := ∑ i, hits a (v + a i)

def Table.wal (P : Table V W) (a : I → V) (s : W) : ℤ :=
  ∑ i, P.eval s (a i)

variable (P : Table V W) (a : I → V)

include P in
theorem Table.cancel_twice (x y : V) : x+y+y=x := by
  rw [add_assoc,P.double,add_zero]

include P in
theorem Table.sum_zero (x y : V) : x+y=0 ↔ y=x := by
  refine ⟨fun h => add_left_cancel (h.trans (P.double x).symm),?_⟩
  rintro rfl
  exact P.double _

theorem Table.inversion (v : V) :
    ∑ s, P.eval s v * P.wal a s = (Fintype.card V : ℤ) * hits a v := by
  simp only [Table.wal,Finset.mul_sum,← P.mult]
  rw [Finset.sum_comm]
  simp only [P.orth,P.sum_zero,hits,Finset.mul_sum,mul_ite,mul_one,mul_zero]

theorem Table.correlation (v : V) :
    ∑ s, P.eval s v * P.wal a s * P.wal a s = (Fintype.card V : ℤ) * pairs a v := by
  rw [pairs,Finset.mul_sum]
  simp only [← P.inversion]
  conv_rhs => rw [Finset.sum_comm]
  simp only [P.mult,← Finset.sum_mul,← Finset.mul_sum,Table.wal]


end BinaryTile
