import PowerFib

namespace RationalPower

private theorem order_interval {n : ℕ} (hn : 25 ≤ n) :
    ∃ r F H : ℕ, 1 ≤ r ∧ 0 < F ∧ 4 * F^2 ≤ n ∧ n < 4 * (F + H)^2 ∧
      F ≤ 2 * H ∧ 3 * H ≤ 2 * F ∧
      ∀ m : ℕ, 2 ≤ m → p m (r+2) = F*m + H ∧ p m (r+1) = H*m + (F-H) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro m hm
    rw [p_step m 1, p_step m 0, p_one hm, p_zero]
    omega
  | succ n _ ih =>
    obtain ⟨r, F, H, hr, hF, hlo, hhi, hFH, hHF, hp⟩ := ih
    by_cases h : n + 1 < 4 * (F + H)^2
    · exact ⟨r, F, H, hr, hF, Nat.le_succ_of_le hlo, h, hFH, hHF, hp⟩
    have hnext : (F + H)^2 < (F + H + F)^2 := by
      have hlt : F + H < F + H + F := by omega
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by omega))
        (Nat.mul_le_mul_left _ (Nat.le_of_lt hlt))
    refine ⟨r+1, F+H, F, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro m hm
    obtain ⟨h₁, h₂⟩ := hp m hm
    change p m (r+1+2) = (F+H)*m + F ∧ p m (r+2) = F*m + (F+H-F)
    rw [p_step m (r+1), h₁, h₂, Nat.add_mul]
    omega

theorem choose_order {n : ℕ} (hn : 25 ≤ n) :
    ∃ r F H : ℕ, 1 ≤ r ∧ 0 < F ∧ 4*F^2 ≤ n ∧ n < 16*F^2 ∧ 10*F ≤ n ∧
      F ≤ 2*H ∧ 3*H ≤ 2*F ∧ ∀ m : ℕ, 2 ≤ m → p m (r+2) = F*m + H := by
  obtain ⟨r, F, H, hr, hF, hlo, hhi, hFH, hHF, hp⟩ := order_interval hn
  refine ⟨r, F, H, hr, hF, hlo, ?_, ?_, hFH, hHF, fun m hm => (hp m hm).1⟩
  · have h : F + H ≤ 2 * F := by omega
    have hs := Nat.mul_le_mul h h
    rw [Nat.mul_mul_mul_comm] at hs
    rw [Nat.pow_two] at hhi ⊢
    omega
  · by_cases h : 3 ≤ F
    · have hs := Nat.mul_le_mul_right F h
      rw [Nat.pow_two] at hlo
      omega
    · omega

end RationalPower
