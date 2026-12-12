import ModDivSequence
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Uniform elementary bounds for integer recurrences and their shifted numerators. -/
namespace DigitTransfer
open Finset
variable {t : ℕ → ℕ} {q : ℕ → ℤ} {R d : ℕ}

lemma weight_mono {i : ℕ} (q : ℕ → ℤ) (hi : i ≤ d) : weight q i ≤ weight q d :=
  sum_le_sum_of_subset (range_mono hi)

lemma convolution_bound {m i T : ℕ} (h : ∀ k < m+i, t k ≤ T) (q : ℕ → ℤ) :
    (∑ j ∈ range i, q (j+1) * (t (m+i-(j+1)) : ℤ)).natAbs ≤ weight q i * T := by
  apply (Int.natAbs_sum_le _ _).trans
  rw [weight, sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (h _ (Nat.sub_lt (by have := mem_range.mp hj; omega)
    (Nat.succ_pos j)))

theorem growth (h : Recurrent t q d) :
    ∃ R : ℕ, 0 < R ∧ ∀ n : ℕ, t n ≤ R ^ (n+1) := by
  let R := weight q d + (∑ j ∈ range d, t j) + 1
  have hp : 0 < R := Nat.succ_pos _
  refine ⟨R, hp, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnd : n < d
    · have hbase : t n ≤ ∑ j ∈ range d, t j :=
        single_le_sum (fun j _ => Nat.zero_le (t j)) (mem_range.mpr hnd)
      have htr : t n ≤ R := by unfold R; omega
      exact htr.trans (by simpa only [pow_one] using
        (Nat.pow_le_pow_right hp (show 1 ≤ n+1 by omega)))
    · have he : n-d+d = n := Nat.sub_add_cancel (by omega)
      have hc := h.2 (n-d)
      have hv : ∀ k < n-d+d, t k ≤ R^n := by
        intro k hk
        exact (ih k (by omega)).trans (Nat.pow_le_pow_right hp (by omega))
      have hw := convolution_bound (m := n-d) (i := d) hv q
      have hneg := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hc)
      rw [Int.natAbs_natCast, Int.natAbs_neg] at hneg
      have hbound : t (n-d+d) ≤ weight q d * R^n := hneg.trans_le hw
      rw [he] at hbound
      rw [pow_succ']
      exact hbound.trans (Nat.mul_le_mul_right _ (by unfold R; omega))

lemma coeff_bound (hp : 0 < R) (hg : ∀ n : ℕ, t n ≤ R ^ (n+1)) (q : ℕ → ℤ)
    {m i : ℕ} (hi : i < d) :
    (coeff t q m i).natAbs ≤ (weight q d + 1) * R ^ (m+d) := by
  have hx : ∀ k ≤ m+i, t k ≤ R^(m+d) :=
    fun k hk => (hg k).trans (Nat.pow_le_pow_right hp (by omega))
  have hc := convolution_bound (m := m) (i := i) (fun k hk => hx k hk.le) q
  rw [coeff, Nat.add_mul, one_mul, Nat.add_comm (weight q d * _)]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_natCast]
  exact Nat.add_le_add (hx _ le_rfl) (hc.trans (Nat.mul_le_mul_right _ (weight_mono q hi.le)))

lemma num_bound (hp : 0 < R) (hg : ∀ n : ℕ, t n ≤ R ^ (n+1))
    (q : ℕ → ℤ) (m d X : ℕ) (hX : 0 < X) :
    X * (num t q X m d).natAbs ≤ d * ((weight q d + 1) * R ^ (m+d)) * X ^ d := by
  let T := (weight q d + 1) * R ^ (m+d)
  suffices ∀ i ≤ d, X * (num t q X m i).natAbs ≤ i * T * X ^ i from this d le_rfl
  intro i
  induction i with
  | zero => simp [num]
  | succ i ih =>
    intro hi
    have hb := ih (Nat.le_of_succ_le hi)
    have hc : (coeff t q m i).natAbs ≤ T * X ^ i :=
      (coeff_bound hp hg q (show i < d from hi)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hX))
    rw [num]
    apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    apply (Nat.mul_le_mul_left X (Nat.add_le_add hb hc)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

end DigitTransfer
