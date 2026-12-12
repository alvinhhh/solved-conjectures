import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Simultaneous bounds on a reduced numerator and denominator. -/
namespace SplcMarket

structure Sized (R n : ℕ) (q : ℚ) : Prop where
  num : q.num.natAbs ≤ R^n
  den : q.den ≤ R^n

namespace Sized

variable {R m n : ℕ} {q r : ℚ}

theorem of_pair {a b : ℤ} (hb : b ≠ 0) (he : q = Rat.divInt a b)
    (ha : a.natAbs ≤ R^m) (hd : b.natAbs ≤ R^m) : Sized R m q := by
  obtain ⟨c,h₁,h₂⟩ := Rat.num_den_mk hb he
  have hc : c ≠ 0 := fun h => hb (by rw [h₂,h,zero_mul])
  have hp := Int.natAbs_pos.mpr hc
  rw [h₁,Int.natAbs_mul] at ha
  rw [h₂,Int.natAbs_mul,Int.natAbs_natCast] at hd
  exact ⟨(Nat.le_mul_of_pos_left _ hp).trans ha,(Nat.le_mul_of_pos_left _ hp).trans hd⟩

theorem product (h : Sized R m q) (g : Sized R n r) : Sized R (m+n) (q*r) := by
  have hb : (q.den : ℤ) * (r.den : ℤ) ≠ 0 := by positivity
  have he : q * r = Rat.divInt (q.num*r.num) ((q.den : ℤ) * (r.den : ℤ)) := by
    have h' := (Rat.divInt_mul_divInt q.num r.num (d₁ := ↑q.den) (d₂ := ↑r.den))
    rwa [Rat.num_divInt_den,Rat.num_divInt_den] at h'
  apply of_pair hb he
  · rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul h.num g.num
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul h.den g.den

theorem ratio (h : Sized R m q) (g : Sized R n r) : Sized R (m+n) (q/r) := by
  rw [div_eq_mul_inv]
  apply h.product
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_sign,Int.natAbs_natCast]
    split
    · simp
    · rw [one_mul]; exact g.den
  · rw [Rat.den_inv]
    split
    · exact r.den_pos.trans_le g.den
    · exact g.num

theorem plus (h : Sized R m q) (g : Sized R n r) (hR : 2 ≤ R) :
    Sized R (m+n+1) (q+r) := by
  have hb : (q.den : ℤ) * (r.den : ℤ) ≠ 0 := by positivity
  apply of_pair hb (Rat.add_num_den q r)
  · apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ,pow_add]
    apply (Nat.add_le_add (Nat.mul_le_mul h.num g.den) (Nat.mul_le_mul h.den g.num)).trans
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ hR
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ,pow_add]
    exact (Nat.mul_le_mul h.den g.den).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem larger (h : Sized R m q) (g : Sized R m r) : Sized R m (max q r) := by
  rcases le_total q r with he | he
  · rwa [max_eq_right he]
  · rwa [max_eq_left he]

theorem smaller (h : Sized R m q) (g : Sized R m r) : Sized R m (min q r) := by
  rcases le_total q r with he | he
  · rwa [min_eq_left he]
  · rwa [min_eq_right he]

theorem grow (h : Sized R m q) (hR : 2 ≤ R) (hm : m ≤ n) : Sized R n q := by
  have hmn : R^m ≤ R^n := Nat.pow_le_pow_right (by omega) hm
  exact ⟨h.num.trans hmn,h.den.trans hmn⟩

theorem of_nat (a : ℕ) (hR : 2 ≤ R) (ha : a ≤ R^m) : Sized R m (a : ℚ) := by
  have h₀ : 0 < R := by omega
  constructor
  · simpa only [Rat.num_natCast,Int.natAbs_natCast] using ha
  · rw [Rat.den_natCast]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem ceiling (h : Sized R m q) : ⌈q⌉₊ ≤ R^m := by
  apply Nat.ceil_le.mpr
  calc
    q = (q.num : ℚ) / q.den := q.num_div_den.symm
    _ ≤ (R^m : ℕ) := by
      apply (div_le_iff₀ (by positivity : (0:ℚ) < q.den)).mpr
      have hn : q.num ≤ ((R^m : ℕ) : ℤ) :=
        Int.le_natAbs.trans (Int.ofNat_le.mpr h.num)
      have ht : (q.num : ℚ) ≤ ((R^m : ℕ) : ℚ) := by exact_mod_cast hn
      have hp : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
      exact ht.trans (le_mul_of_one_le_right (by positivity) hp)

end Sized
end SplcMarket

#print axioms SplcMarket.Sized
#print axioms SplcMarket.Sized.of_pair
#print axioms SplcMarket.Sized.product
#print axioms SplcMarket.Sized.ratio
#print axioms SplcMarket.Sized.plus
#print axioms SplcMarket.Sized.larger
#print axioms SplcMarket.Sized.smaller
#print axioms SplcMarket.Sized.grow
#print axioms SplcMarket.Sized.of_nat
#print axioms SplcMarket.Sized.ceiling
