import PowerMid

namespace RationalPower.Balance

/-- Evaluate the middle interval by its exact primitive. Below the saturation
point, the deficit at the right endpoint is bounded by the left interval length. -/
theorem reflected_tail {A H K p : ℕ} (ha : 2 * H ≤ A) (hk : H ≤ K)
    (hcap : 2 * K ≤ A + H) (hp : p ≤ H) :
    ∃ t : ℕ, t ≤ H ∧
      (H : ℝ) * ((K : ℝ) - H) + isum K (A + H - K) (fun j => charge j p) ≤
        (t : ℝ) * A - 3 / 2 * (t : ℝ) ^ 2 := by
  have hle : K ≤ A + H - K := Nat.le_sub_of_add_le (by rw [← two_mul]; exact hcap)
  have hka : K ≤ A + H := le_trans hle (Nat.sub_le _ _)
  have hA : 2 * (H : ℝ) ≤ A := by exact_mod_cast ha
  have hK : (H : ℝ) ≤ K := Nat.cast_le.mpr hk
  have hC : 2 * (K : ℝ) ≤ (A : ℝ) + H := by exact_mod_cast hcap
  have hP : (p : ℝ) ≤ H := Nat.cast_le.mpr hp
  have h0 : 0 ≤ (H : ℝ) := Nat.cast_nonneg _
  have hKP : 0 ≤ (K : ℝ) - p := sub_nonneg.mpr (hP.trans hK)
  have hVP : 0 ≤ (A : ℝ) + H - K - p := by linarith only [hC, hKP]
  rw [sum_charge hle]
  simp only [energy, pos, Nat.cast_sub hka, Nat.cast_add, max_eq_right hKP, max_eq_right hVP]
  rcases le_total (2 * (p : ℝ)) H with h | h
  · refine ⟨H, le_rfl, ?_⟩
    rw [max_eq_right (show 0 ≤ (A : ℝ) + H - K - 2 * p by linarith only [hC, hK, h]),
      max_eq_right (show 0 ≤ (K : ℝ) - 2 * p by linarith only [hK, h])]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hC),
      mul_nonneg h0 (sub_nonneg.mpr hA)]
  · refine ⟨p, hp, ?_⟩
    rcases le_total (2 * (p : ℝ)) K with hsat | hsat
    · rw [max_eq_right (show 0 ≤ (A : ℝ) + H - K - 2 * p by linarith only [hC, hsat]),
        max_eq_right (sub_nonneg.mpr hsat)]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hsat),
        sq_nonneg ((H : ℝ) - 3 / 2 * p), sq_nonneg (p : ℝ)]
    · rw [max_eq_left (sub_nonpos.mpr hsat)]
      rcases le_total (2 * (p : ℝ)) ((A : ℝ) + H - K) with hv | hv
      · rw [max_eq_right (sub_nonneg.mpr hv)]
        linarith only [sq_nonneg ((H : ℝ) - p), sq_nonneg ((K : ℝ) - H)]
      · rw [max_eq_left (sub_nonpos.mpr hv)]
        have hdef : 2 * (p : ℝ) - ((A : ℝ) + H - K) ≤ (K : ℝ) - H := by
          linarith only [hP, hA]
        have hsq := mul_self_le_mul_self (sub_nonneg.mpr hv) hdef
        linarith only [hsq, sq_nonneg ((H : ℝ) - p)]

end RationalPower.Balance
