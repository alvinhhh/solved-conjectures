import PowerSchedule
import PowerEnergy
import PowerEnding
import PowerArea
import PowerSquare

/-! The two bounds for the total midpoint charge, separated at N = 3D.
The first uses every interval at once. Only the second needs pair and gap data. -/
namespace RationalPower.Balance

theorem envelope {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1)
    {N H A D : ℕ} (ps : List (ℕ × ℕ)) (b : ℕ → ℝ)
    (hN : A + D = N) (hA : H ≤ A) (hD : H ≤ D)
    (hb : ∀ j ∈ Finset.Ico 0 H, 1 ≤ b j)
    (hex : isum 0 H (fun j => b j - 1) ≤ (D : ℝ) - H)
    (hk : ∀ j ∈ Finset.Ico 0 H, active ps j ≤ 1 + b j)
    (ht : ∀ j ∈ Finset.Icc H N, isum j N (active ps) ≤ ((A - j : ℕ) : ℝ))
    (hs : 3 * D < N → Schedule φ b (bill ps charge) H ∧ Ending H N A D (bill ps charge)) :
    isum 0 N (bill ps charge) ≤ φ / 14 * (N : ℝ)^2 := by
  by_cases hx : N ≤ 3 * D
  · have hcoeff : 0 ≤ 2 - φ := by linarith only [(golden_bounds hp he).2]
    have hsize : 3 * (A : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : 3 * A ≤ 2 * N)
    exact (weighted_charge hp he ps N).trans
      ((mul_le_mul_of_nonneg_left (area hA hN (active ps) b hk hb hex ht) hcoeff).trans
        (large_square hp he (Nat.cast_nonneg H) (Nat.cast_le.mpr hA) hsize))
  · obtain ⟨hsch,hend⟩ := hs (by omega)
    obtain ⟨t,htd,htail⟩ := ending hD (by omega) (by omega) _ hend
    have hpre := scheduled hp he hb hex hsch
    have hsize : 3 * (D : ℝ) ≤ N := by exact_mod_cast (by omega : 3 * D ≤ N)
    have hbound := final_square hp he (Nat.cast_nonneg t) (Nat.cast_le.mpr htd) hsize
    have heq : (N : ℝ) - D = A := by
      have hsum : (A : ℝ) + D = N := by exact_mod_cast hN
      linarith only [hsum]
    rw [heq] at hbound
    rw [isum_split (Nat.zero_le H) (show H ≤ N by omega)]
    linarith only [hpre,htail,hbound]

end RationalPower.Balance
