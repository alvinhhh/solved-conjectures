import RowsPatterns

/-! Products count choices of positions. The singled-out letter can be
inserted in a gap of the other pattern or share one of its positions. -/

namespace BinomialRows

variable {α : Type*} [LinearOrder α]

theorem shuffle_two (a b : α) (w : List α) :
    occ [a] w * occ [b] w = occ [a,b] w + occ [b,a] w +
      if a = b then occ [a] w else 0 := by
  induction w with
  | nil => simp [occ]
  | cons d w ih =>
    by_cases ha : a = d
    · subst d
      by_cases hb : a = b
      · subst b
        simp only [ite_true] at ih
        simp only [occ, ite_true, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      · simp [occ, hb, Ne.symm hb, Nat.add_mul, ih]
        omega
    · by_cases hb : b = d
      · subst d
        simp [occ, ha, Nat.mul_add, ih]
        omega
      · simpa [occ, ha, hb] using ih

theorem shuffle_three (a b c : α) (w : List α) :
    occ [a] w * occ [b,c] w = occ [a,b,c] w + occ [b,a,c] w + occ [b,c,a] w +
      (if a = b then occ [b,c] w else 0) + (if a = c then occ [b,c] w else 0) := by
  induction w with
  | nil => simp [occ]
  | cons d w ih =>
    by_cases hb : b = d
    · subst d
      have h := shuffle_two a c w
      by_cases ha : a = b
      · subst a
        by_cases hc : b = c
        · subst c
          simp only [occ, ite_true, Nat.add_mul, Nat.mul_add, Nat.one_mul] at ih h ⊢
          omega
        · simp only [occ, ite_true, ite_eq_right hc, Nat.add_zero, Nat.add_mul,
            Nat.mul_add, Nat.one_mul] at ih h ⊢
          omega
      · by_cases hc : a = c
        · subst c
          simp only [occ, ite_true, ite_eq_right ha, Nat.add_zero, Nat.mul_add] at ih h ⊢
          omega
        · simp only [occ, ite_true, ite_eq_right ha, ite_eq_right hc,
            Nat.add_zero, Nat.mul_add] at ih h ⊢
          omega
    · by_cases ha : a = d
      · subst d
        simp only [occ, ite_true, ite_eq_right hb, Nat.add_zero,
          Nat.add_mul, Nat.one_mul]
        omega
      · simpa [occ, hb, ha] using ih

end BinomialRows
