import BinaryTileDivisibility
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Basic

/-! A positive correlation is at least the mean. Since the origin lies
strictly above it, a direction of zero correlation must exist. -/

namespace BinaryTile

variable {V W I : Type} [AddCommGroup V] [Fintype V] [Fintype W] [Zero W]
    [Fintype I] [DecidableEq V] {P : Table V W} {a : I → V} {m : ℤ}

omit [AddCommGroup V] [Fintype V] in
theorem hits_nonneg (a : I → V) (v : V) : 0 ≤ hits a v :=
  Finset.sum_nonneg (fun i _ => by split <;> decide)

omit [Fintype V] in
theorem pairs_nonneg (a : I → V) (v : V) : 0 ≤ pairs a v :=
  Finset.sum_nonneg (fun _ _ => hits_nonneg _ _)

include P in
theorem pairs_total (a : I → V) :
    ∑ v, pairs a v = (Fintype.card I : ℤ) * Fintype.card I := by
  have e (v x y : V) : y = v+x ↔ v = y+x := by
    constructor
    · rintro rfl
      exact (P.cancel_twice _ _).symm
    · rintro rfl
      exact (P.cancel_twice _ _).symm
  unfold pairs
  rw [Finset.sum_comm]
  have fi (i : I) : ∑ v, hits a (v + a i) = (Fintype.card I : ℤ) := by
    unfold hits
    rw [Finset.sum_comm]
    have each (j : I) : (∑ v, if a j = v + a i then (1 : ℤ) else 0) = 1 := by
      calc
        _ = ∑ v : V, if v = a j + a i then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          exact if_congr (e v (a i) (a j)) rfl rfl
        _ = 1 := by simp
    simp [each]
  simp [fi]

theorem missing_shift (h : P.Half a m) (ha : Function.Injective a)
    (size : (Fintype.card I : ℤ) = 2*m) {r : ℤ}
    (ratio : (Fintype.card V : ℤ) = (Fintype.card I : ℤ) * (2*r))
    (small : Fintype.card I < Fintype.card V) (pos : 0 < Fintype.card I) :
    ∃ v, pairs a v = 0 := by
  by_contra! bad
  have vp : (0 : ℤ) < Fintype.card V := by omega
  have ip : (0 : ℤ) < Fintype.card I := by omega
  have ge (v : V) : (Fintype.card I : ℤ) * Fintype.card I ≤
      (Fintype.card V : ℤ) * pairs a v := by
    have pp : 0 < pairs a v := lt_of_le_of_ne (pairs_nonneg a v) (Ne.symm (bad v))
    have nz := ne_of_gt (mul_pos vp pp)
    have bound := Int.natAbs_le_of_dvd_ne_zero (correlation_dvd h ha size ratio v) nz
    have p1 := mul_pos ip ip
    have p2 := mul_pos vp pp
    omega
  have strict : (Fintype.card I : ℤ) * Fintype.card I <
      (Fintype.card V : ℤ) * pairs a 0 := by
    rw [pairs_origin ha]
    exact mul_lt_mul_of_pos_right (by omega) ip
  have impossible : ∑ _v : V, (Fintype.card I : ℤ) * Fintype.card I <
      ∑ v, (Fintype.card V : ℤ) * pairs a v :=
    Finset.sum_lt_sum (fun v _ => ge v) ⟨0,Finset.mem_univ _,strict⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
      pairs_total (P := P)] at impossible
  exact (lt_irrefl _ impossible)


end BinaryTile
