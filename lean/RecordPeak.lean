import RecordCurvature

/-! Assemble strict log-concavity from the gain, value and second-difference
bounds. This step uses no lower bound on the second difference. -/
noncomputable section
namespace ForestPeak

theorem product_strict {K h p a L M N : ℝ}
    (hK : 9 ≤ K) (hp : 0 < p) (hpk : 0 ≤ 1-K*p)
    (hhn : 0 ≤ h) (hh : 400*h^2 ≤ 169*K)
    (ha : 0 < a) (hL : 0 ≤ L) (hLt : L ≤ (K-1)*a)
    (hM : (K-h)*a ≤ M) (hd : a ≤ M-L)
    (hJ : N-2*M+L ≤ curv K h p * a) :
    (1-K*p) * (L*N) < (1-(K-1)*p)*M^2 := by
  have hKp : 0 < K := by linarith
  have hc : 0 ≤ curv K h p := by unfold curv; positivity
  have hJ₁ : L*N ≤ M^2 - a^2 + ((K-1)*a)*(curv K h p*a) := by
    have hJ₂ := mul_le_mul_of_nonneg_left hJ hL
    have hJ₃ := mul_le_mul_of_nonneg_right hLt (mul_nonneg hc ha.le)
    linarith only [hJ₂, hJ₃, mul_self_le_mul_self ha.le hd]
  have hb : 0 ≤ (K-h)*a :=
    mul_nonneg (by linarith [harm_center hK hh]) ha.le
  have hM₂ := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hb hM) hp.le
  have hs := mul_lt_mul_of_pos_right (curv_strict hK hh hhn hp hpk) (pow_pos ha 2)
  linarith only [mul_le_mul_of_nonneg_left hJ₁ hpk, hM₂, hs]

theorem Kernel.interior {p t : ℝ} {k : ℕ} {g b u : Seq}
    (H : Kernel p t k g b) (hk : 9 ≤ k) (hp : 0 < p)
    (hu : ∀ i, u i = v b i + p * conv d u i) :
    (1-(k : ℝ)*p) * (prevVal p k b * nextVal t k b u) <
      (1-((k : ℝ)-1)*p)*(midVal k b)^2 := by
  have h₂ : 2 ≤ k := by omega
  exact product_strict (by exact_mod_cast hk) hp (by linarith [H.mass, H.ht])
    (harm_nonneg k) (harm_large k hk).2 (H.acc_pos (k-1) (by omega))
    (H.prev_nn h₂) (H.gain_top h₂) H.value_range.1 (H.gain h₂) (H.second_upper h₂ hu)

end ForestPeak
