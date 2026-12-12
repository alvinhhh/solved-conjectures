import Init

namespace DigitTransfer

/-- Separate the whole multiples of B from the contribution of the remainder. -/
theorem mul_div_split (D U B : Nat) :
    D * U / B = D * (U / B) + D * (U % B) / B := by
  cases B with
  | zero => simp
  | succ b =>
    have hB := Nat.succ_pos b
    calc
      D * U / b.succ =
          D * (U % b.succ + b.succ * (U / b.succ)) / b.succ := by
            rw [Nat.mod_add_div]
      _ = D * (U / b.succ) + D * (U % b.succ) / b.succ := by
            rw [Nat.mul_add, Nat.mul_left_comm D b.succ,
                Nat.add_mul_div_left _ _ hB, Nat.add_comm]

/-- Whole multiples of B contribute multiples of C, even after scaling. -/
theorem scaled_mod_remainder (U B C K : Nat) :
    (K * (C * U) / B) % C = (K * (C * (U % B)) / B) % C := by
  rw [← Nat.mul_assoc, mul_div_split, Nat.mul_assoc, Nat.mul_left_comm K C,
      Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mul_assoc]

theorem scaled_digit {U B C K t : Nat} (hB : 0 < B) (hK : 0 < K) (hKC : K ≤ C)
    (ht : (C * U / B) % C = t) (hkt : (K * (C * U) / B) % C = K * t) :
    t * B ≤ C * (U % B) ∧ K * (C * (U % B)) < (K * t + 1) * B ∧ K * t < C := by
  have hC := Nat.lt_of_lt_of_le hK hKC
  have hsmall : C * (U % B) / B < C :=
    (Nat.div_lt_iff_lt_mul hB).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt U hB) hC)
  have hdigit : C * (U % B) / B = t := by
    rw [mul_div_split, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall] at ht
    exact ht
  have hbound : K * t < C := hkt ▸ Nat.mod_lt (K * (C * U) / B) hC
  let delta := K * (C * (U % B) % B) / B
  have hdelta : delta < K :=
    (Nat.div_lt_iff_lt_mul hB).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hB) hK)
  have hsplit : K * (C * (U % B)) / B = K * t + delta := by
    rw [mul_div_split K, hdigit]
  have hzero : delta = 0 := by
    rw [scaled_mod_remainder, hsplit] at hkt
    have hsum := Nat.mod_add_div (K * t + delta) C
    rw [hkt] at hsum
    have hmultiple := Nat.add_left_cancel hsum
    have hmod : delta % C = 0 := by
      rw [← hmultiple, Nat.mul_mod_right]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hdelta hKC)).symm.trans hmod
  refine ⟨?_, (Nat.div_lt_iff_lt_mul hB).mp ?_, hbound⟩
  · rw [← hdigit]
    exact Nat.div_mul_le_self _ _
  · rw [hsplit, hzero, Nat.add_zero]
    exact Nat.lt_succ_self _

end DigitTransfer
