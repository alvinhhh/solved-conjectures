import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-! An explicit natural-number cutoff for polynomial powers of the number
of bits. This avoids any asymptotic assumptions on the chosen scales. -/
namespace BinomialRows.Stream

def lead (m : ℕ) := 2^(m+1)*Nat.factorial (m+1)
def cutoff (C m : ℕ) := 2^max (2*(m+1)) (lead m*C^m)

theorem cutoff_pos (C m : ℕ) : 0 < cutoff C m := Nat.pow_pos (by decide : 0 < 2)

private theorem extra_power (m t : ℕ) (h : 2*(m+1) ≤ t) :
    (t+1)^(m+1) ≤ lead m * 2^t := by
  calc
    _ ≤ (2*(t+1-(m+1)))^(m+1) := Nat.pow_le_pow_left (by omega) _
    _ = 2^(m+1)*(t+1-(m+1))^(m+1) := Nat.mul_pow _ _ _
    _ ≤ 2^(m+1)*t.descFactorial (m+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = lead m * t.choose (m+1) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,lead,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

theorem bit_scale {C m n : ℕ} (hn : cutoff C m ≤ n) :
    (C * (n.log2+1))^m ≤ n := by
  have hp := (cutoff_pos C m).trans_le hn
  have ht : max (2*(m+1)) (lead m*C^m) ≤ n.log2 := (Nat.le_log2 hp.ne').mpr hn
  have he := extra_power m n.log2 ((le_max_left _ _).trans ht)
  have hf : lead m*C^m ≤ n.log2 := (le_max_right _ _).trans ht
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n.log2)
  calc
    _ = C^m * (n.log2+1)^(m+1) := by rw [Nat.mul_pow,Nat.pow_succ, Nat.mul_assoc]
    _ ≤ C^m * (lead m * n) :=
      Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left _ (Nat.log2_self_le hp.ne')))
    _ = n * (lead m*C^m) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (hf.trans (Nat.le_succ _))

end BinomialRows.Stream

#print axioms BinomialRows.Stream.lead
#print axioms BinomialRows.Stream.cutoff
#print axioms BinomialRows.Stream.cutoff_pos
#print axioms BinomialRows.Stream.bit_scale
