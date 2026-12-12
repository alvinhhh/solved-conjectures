import AverageDenseParameters

noncomputable section
namespace Transport.Average
open Filter

theorem dense_from_estimates
    (prime_interval : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, Nat.Prime q ∧ (1 - δ) * x ≤ q ∧ (q : ℝ) ≤ x)
    (plane_lower : ∀ {m n q : ℕ}, 1 ≤ m → m ≤ n → q.Prime →
      (q : ℝ) ^ 2 + 2 * q * ((n : ℝ) / m) ≤ n → (n : ℝ) / m < q →
      (q : ℝ) ^ 3 / ((n : ℝ) / m) - (q : ℝ) ^ 2 ≤ (D m n : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T M : ℕ, 0 < T ∧ ∀ m n : ℕ, M ≤ m → m ≤ n →
      T * n ≤ m * (m - 1) → (1 - ε) * U m n ≤ (D m n : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, 2, by omega, ?_⟩
    intro m n hm hmn _
    have hu := U_pos hm (by omega : 0 < n)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le).trans
      (Nat.cast_nonneg (D m n))
  have hεle : ε ≤ 1 := le_of_lt (lt_of_not_ge hε1)
  let η := ε / 16
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : η ≤ 1 / 8 := by dsimp [η]; linarith
  have hη1 : 0 < 1 - η := by linarith
  have herr : 7 * η ≤ ε := by dsimp [η]; linarith
  obtain ⟨T, hT⟩ := exists_nat_ge (1 / η ^ 2)
  have hTscale : 1 ≤ η ^ 2 * (T : ℝ) := by
    have := (div_le_iff₀ (sq_pos_of_pos hη)).mp hT
    nlinarith only [this]
  have hTpos : 0 < T := by
    by_contra h
    have : T = 0 := by omega
    norm_num [this] at hTscale
  have ht : Tendsto (fun n : ℕ => (1 - η) * Real.sqrt (n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη1
  have hp := ht.eventually (prime_interval η hη)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hp
  refine ⟨T, max M 2, hTpos, ?_⟩
  intro m n hm hmn hregime
  have hm2 : 2 ≤ m := (le_max_right M 2).trans hm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨q, hq, hqlo, hqhi⟩ := hM n (((le_max_left M 2).trans hm).trans hmn)
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hscale : Real.sqrt (n : ℝ) ^ 2 = (m : ℝ) * ((n : ℝ) / m) := by
    rw [Real.sq_sqrt hn0.le, mul_div_cancel₀ _ hm0.ne']
  have hdense := dense_density_bound hη hTscale hm1 hmn hregime
  have hqlo' : (1 - 2 * η) * Real.sqrt (n : ℝ) ≤ (q : ℝ) := by
    have he := mul_le_mul_of_nonneg_right (sq_nonneg η) hsqrt.le
    nlinarith only [hqlo, he]
  obtain ⟨hbudget, hqd, hbound⟩ := dense_scalar hη hηsmall hsqrt
    (div_pos hn0 hm0) hm0 hscale hdense hqlo' hqhi
    (U_le_mul_sqrt hm1 hn) hεle herr
  rw [Real.sq_sqrt hn0.le] at hbudget
  exact hbound.trans (plane_lower hm1 hmn hq hbudget hqd)

end Transport.Average
