import StreamPack
import WeightedEstimate
import Mathlib.Algebra.BigOperators.Intervals

/-! Multiplying the coefficient bounds gives precisely the two
triangular exponents of the weighted estimate. -/
noncomputable section
namespace BinomialRows.Stream
open Finset Weighted

def packFactor (p d : ℕ) := shiftFactor p d * ((stretch d+2)*d^2)^(d+1)

theorem sum_positive (d : ℕ) : ∑ j : Fin (d+1), (j.val+1) = upper_degree d := by
  have h := sum_range_id (d+1+1)
  rw [sum_range_succ' (fun i => i),add_zero,Nat.succ_sub_one,Nat.mul_comm (d+1+1)] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  exact h

theorem sum_lower (d : ℕ) : ∑ j : Fin (d+1), (j.val-1) = lower_degree d := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.zero_sub,zero_add,Fin.val_succ,Nat.add_sub_cancel]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  exact sum_range_id d

variable {d n P ℓ Z : ℕ}

theorem volume (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hl : ℓ ≤ n) (hp : n^(d+1) ≤ P)
    (hz : 0 < Z) (p : ℕ) :
    ℓ ^ upper_degree d * (shiftFactor p d * Z * ∏ h, digits d n P ℓ Z h) ≤
      P^(d+1) * (packFactor p d * n^lower_degree d) * Z^(d+2) := by
  have hn := lt_of_lt_of_le hℓ hl
  let D := ((stretch d+2)*d^2) * (Z*P)
  have aux (i : Fin (d+1)) :
      ℓ^(i.val+1) * digits d n P ℓ Z i ≤ D * n^(i.val-1) := by
    have hs : scale d n i.val ≤ d^2*n^(i.val-1) := by
      rw [scale]
      split
      · exact Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos hn)
      · exact le_rfl
    have hu : ℓ^(i.val+1) ≤ Z*P := (Nat.pow_le_pow_left hl _).trans
      ((Nat.pow_le_pow_right hn (by omega : i.val+1 ≤ d+1)).trans
        (hp.trans (Nat.le_mul_of_pos_left P hz)))
    rw [mul_comm]
    apply (radix_size (scale_pos hd hn i.val) hu (stretch d)).trans
    exact (Nat.mul_le_mul_left _ hs).trans_eq (by unfold D; ac_rfl)
  have he := prod_le_prod (s:=univ) (fun i _ => aux i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,sum_positive,sum_lower] at he
  calc
    _ = shiftFactor p d * Z * (ℓ ^ upper_degree d * ∏ h, digits d n P ℓ Z h) := by ac_rfl
    _ ≤ shiftFactor p d * Z * (D^(d+1) * n^lower_degree d) :=
      Nat.mul_le_mul_left _ he
    _ = _ := by
      unfold D packFactor
      rw [Nat.mul_pow _ (Z*P),Nat.mul_pow Z P,Nat.pow_succ Z (d+1)]
      ring

theorem from_volume {p t m : ℕ}
    (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hl : ℓ ≤ n) (hp : n^(d+1) ≤ P)
    (hm : m ≤ (shiftFactor p d * 2^t * ∏ h, digits d n P ℓ (2^t) h)^p) :
    (ℓ ^ upper_degree d)^p * m ≤
      (P^(d+1))^p * (packFactor p d * n^lower_degree d)^p * 2^((d+2)*p*t) := by
  apply (Nat.mul_le_mul_left _ hm).trans
  rw [← Nat.mul_pow]
  apply (Nat.pow_le_pow_left (volume hd hℓ hl hp (Nat.pow_pos (by decide : 0 < 2)) p) p).trans
  rw [Nat.mul_pow,Nat.mul_pow _ (packFactor p d * n^lower_degree d),
    ← Nat.pow_mul (2^t) (d+2) p,← Nat.pow_mul 2 t,show t*((d+2)*p) = (d+2)*p*t by ac_rfl]

end BinomialRows.Stream

#print axioms BinomialRows.Stream.packFactor
#print axioms BinomialRows.Stream.sum_positive
#print axioms BinomialRows.Stream.sum_lower
#print axioms BinomialRows.Stream.volume
#print axioms BinomialRows.Stream.from_volume
