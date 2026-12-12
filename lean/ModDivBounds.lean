import ModDivGrowth

/-! The leading term controls the denominator. Nonnegativity of the sequence
forces every shifted numerator to be nonnegative at a large positive base. -/
namespace DigitTransfer
open Finset
variable {t : ℕ → ℕ} {q : ℕ → ℤ} {R X d : ℕ}

lemma den_bound (q : ℕ → ℤ) (d : ℕ) (hx : 0 < X) :
    X * (den q X d - (X : ℤ)^d).natAbs ≤ weight q d * X^d := by
  induction d with
  | zero => simp [den, weight]
  | succ d ih =>
    have he : den q X (d+1) - (X : ℤ)^(d+1) =
        (X : ℤ) * (den q X d - (X : ℤ)^d) + q (d+1) := by
      rw [den, pow_succ]; ring
    rw [he]
    apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
    rw [Int.natAbs_mul, Int.natAbs_natCast, show weight q (d+1) =
      weight q d + (q (d+1)).natAbs by rw [weight, weight, sum_range_succ]]
    have ha : (q (d+1)).natAbs ≤ (q (d+1)).natAbs * X^d :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos hx)
    apply (Nat.mul_le_mul_left X (Nat.add_le_add ih ha)).trans
    rw [pow_succ]; exact le_of_eq (by ring)

lemma den_estimates (hd : 0 < d) (hx : weight q d < X) :
    0 < den q X d ∧ X * X^(d-1) ≤ (den q X d).toNat + weight q d * X^(d-1) ∧
      (den q X d).toNat ≤ X * X^(d-1) + weight q d * X^(d-1) := by
  have hX : 0 < X := by omega
  have he : X^d = X * X^(d-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hb := den_bound q d hX
  rw [he, Nat.mul_left_comm (weight q d)] at hb
  have ha := Nat.le_of_mul_le_mul_left hb hX
  rw [← Int.natCast_pow, he, Int.natCast_mul] at ha
  have hlt := Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos hX (n := d-1))
  omega

lemma num_nonneg (h : Recurrent t q d) (hp : 0 < R)
    (hg : ∀ n : ℕ, t n ≤ R ^ (n+1)) (hx : 2*R ≤ X) (hb : 0 < den q X d)
    (m : ℕ) : 0 ≤ num t q X m d := by
  have hX : 0 < X := by omega
  by_contra hn
  have hneg : ∀ k : ℕ, num t q X (m+k) d ≤ -((X^k : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simp only [Nat.add_zero, pow_zero, Int.natCast_one]; omega
    | succ k ih =>
      have hs := shift h X (m+k)
      have ha : (0 : ℤ) ≤ (t (m+k) : ℤ) * den q X d :=
        Int.mul_nonneg (Int.natCast_nonneg _) hb.le
      have hc := Int.mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg X)
      rw [Int.mul_neg, ← Int.natCast_mul, ← pow_succ'] at hc
      rw [← Nat.add_assoc]
      omega
  let A := d * ((weight q d + 1) * R^(m+d)) * X^d
  have hsmall : 2^A ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp (n := A))
    have hgrow : X^A ≤ (num t q X (m+A) d).natAbs := by
      have hh := hneg A
      omega
    calc
      2^A * R^A = (2*R)^A := (mul_pow _ _ _).symm
      _ ≤ X^A := Nat.pow_le_pow_left hx _
      _ ≤ _ := hgrow
      _ ≤ X * (num t q X (m+A) d).natAbs := Nat.le_mul_of_pos_left _ hX
      _ ≤ _ := num_bound hp hg q (m+A) d X hX
      _ = A * R^A := by
        rw [show m+A+d = m+d+A by omega, pow_add]
        unfold A
        ring
  exact (Nat.not_lt_of_ge hsmall) (Nat.lt_two_pow_self)

end DigitTransfer
