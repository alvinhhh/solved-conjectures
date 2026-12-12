import CoverLoss
import CoverGreedy
import CoverScalar

/-! Submultiplicativity of the covering function on coprime positive integers. -/
namespace CoverIndex
open Finset

lemma mass_ratio_le {m : ℕ} (hm : 0 < m) : mass m / (1 + mass m) ≤ rho m := by
  have hmp : (0 : ℚ) < m := by exact_mod_cast hm
  rw [rho, le_div_iff₀ hmp, mul_comm, ← mul_div_assoc]
  exact le_trans (lower hm (fun _ => 0)) (by exact_mod_cast card_hits_le m (fun _ => 0))

private lemma strict_ordered {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hcop : m.Coprime n) (h : rho m ≤ rho n) : c (m * n) < c m * c n := by
  have hm' : 0 < m := by omega
  have hn' : 0 < n := by omega
  unfold c
  by_cases hp : (1 + rho m) * (1 + rho n) ≤ 2
  · have hsmall := correction (rho_pos hm) h (mass_nonneg m) (mass_nonneg n)
      hp (mass_ratio_le hm') (greedy hn')
    linarith only [fibre_bound hm' hn' hcop, hsmall]
  · linarith only [not_le.mp hp, rho_le_one (Nat.mul_pos hm' hn')]

/-- Both factors greater than one force strict inequality. -/
theorem strict {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hcop : m.Coprime n) :
    c (m * n) < c m * c n := by
  rcases le_total (rho m) (rho n) with h | h
  · exact strict_ordered hm hn hcop h
  · rw [Nat.mul_comm, mul_comm (c m)]
    exact strict_ordered hn hm hcop.symm h

/-- McNew and Setty, Conjecture 4.4. -/
theorem submultiplicative (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    c (m * n) ≤ c m * c n := by
  by_cases hm1 : m = 1
  · simp [hm1]
  by_cases hn1 : n = 1
  · simp [hn1]
  exact (strict (by omega) (by omega) hcop).le

theorem equality_iff (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    c (m * n) = c m * c n ↔ m = 1 ∨ n = 1 := by
  constructor
  · intro h
    by_contra he
    have hm' : 1 < m := by omega
    have hn' : 1 < n := by omega
    exact (strict hm' hn' hcop).ne h
  · rintro (rfl | rfl) <;> simp

end CoverIndex
