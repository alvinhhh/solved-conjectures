import PowerMid
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Bound the total allocation on the increasing prefix by summing the
baseline midpoints and putting every excess unit at the last endpoint. -/
noncomputable section
namespace RationalPower.Balance

def allot (φ : ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ := 2 * c φ * mid j * b j

theorem allocation {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1)
    {H D : ℕ} (b : ℕ → ℝ) (hb : ∀ j ∈ Finset.Ico 0 H, 1 ≤ b j)
    (hex : isum 0 H (fun j => b j - 1) ≤ (D : ℝ) - H) :
    isum 0 H (allot φ b) ≤ c φ * (D : ℝ)^2 := by
  have hc : 0 ≤ c φ := by
    have hφ := (golden_bounds hp he).2
    unfold c
    linarith only [hφ]
  have hmid := sum_mid (Nat.zero_le H)
  rw [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hmid
  have hsum : isum 0 H (allot φ b) ≤
      isum 0 H (fun j => 2 * c φ * mid j + 2 * c φ * H * (b j - 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ H := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2
    have hh : mid j ≤ H := by unfold mid; linarith only [hj']
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc)) (sub_nonneg.mpr (hb j hj))
    unfold allot
    linarith only [ht]
  have hH : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
  have hy := mul_le_mul_of_nonneg_left hex (show 0 ≤ 2*c φ*(H : ℝ) by positivity)
  have hz := mul_nonneg hc (sq_nonneg ((D : ℝ) - H))
  unfold isum at hmid hy hsum ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmid] at hsum
  linarith only [hsum, hy, hz]

theorem telescope {m : ℕ} (t : ℕ → ℕ) (reserve cost funding : ℕ → ℝ)
    (ht : ∀ i, i < m → t i ≤ t (i+1))
    (hpay : ∀ i, i < m →
      isum (t i) (t (i+1)) cost + reserve (i+1) ≤
        reserve i + isum (t i) (t (i+1)) funding) :
    isum (t 0) (t m) cost + reserve m ≤ reserve 0 + isum (t 0) (t m) funding := by
  have hmono : ∀ i, i ≤ m → t 0 ≤ t i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (ht i (by omega))
  induction m with
  | zero => simp [isum]
  | succ m ih =>
    have h := ih (fun i hi => ht i (by omega)) (fun i hi => hpay i (by omega))
      (fun i hi => hmono i (by omega))
    have hx := hmono m (by omega)
    have hy := ht m (by omega)
    rw [isum_split hx hy cost, isum_split hx hy funding]
    linarith only [h, hpay m (by omega)]

end RationalPower.Balance
end
