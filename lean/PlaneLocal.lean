import PlaneRare
import PlaneJensen

/-! Replacing the slice variance by the incidence density in the exponential gap. -/

namespace SteinerTime
open Finset
universe u

private theorem exp_transfer {e v t p r l a b B K M : ℝ}
    (hr : 1 ≤ r) (hl : 1 ≤ l) (ha : 0 ≤ a) (hu : a ≤ 8*l/r)
    (hb : 0 ≤ b) (hb' : b ≤ B) (ht : 0 ≤ t) (ht' : t ≤ K)
    (hp : p ≤ 1/r) (hm : 0 ≤ M) (hv : 0 ≤ v)
    (hd : |v - t*p| ≤ M/r^2)
    (he : |e - a^2/2*v| ≤ 10*a^3*b*v) :
    |e - a^2*p/2*t| ≤ (10*8^3*B*(K+M) + 8^2/2*M) * l^3 / r^4 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hB := hb.trans hb'
  have htp : t*p ≤ K/r := by
    calc
      _ ≤ t*(1/r) := mul_le_mul_of_nonneg_left hp ht
      _ ≤ K*(1/r) := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ = _ := by ring
  have hr2 : r ≤ r^2 := by simpa using pow_le_pow_right₀ hr (by decide : 1 ≤ (2:ℕ))
  have hv' : v ≤ (K+M)/r := by
    have hd' := (le_abs_self _).trans hd
    have hdm := div_le_div_of_nonneg_left hm hr0 hr2
    rw [add_div]
    linarith only [hd', hdm, htp]
  have hc : 10*a^3*b*v ≤ 10*(8*l/r)^3*B*((K+M)/r) := by
    have h3 := pow_le_pow_left₀ ha hu 3
    have h3' := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 10 by norm_num)
    exact mul_le_mul (mul_le_mul h3' hb' hb (by positivity)) hv' hv (by positivity)
  have hq : a^2/2 * |v-t*p| ≤ (8*l/r)^2/2 * (M/r^2) :=
    mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hu 2) (by norm_num))
      hd (abs_nonneg _) (by positivity)
  calc
    _ = |(e-a^2/2*v) + a^2/2*(v-t*p)| := by congr 1; ring
    _ ≤ |e-a^2/2*v| + |a^2/2*(v-t*p)| := abs_add_le _ _
    _ ≤ 10*(8*l/r)^3*B*((K+M)/r) + (8*l/r)^2/2 * (M/r^2) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ a^2/2 by positivity)]
      exact add_le_add (he.trans hc) hq
    _ = (10*8^3*B*(K+M)*l^3 + 8^2/2*M*l^2) / r^4 := by ring
    _ ≤ _ := by
      rw [add_mul (10*8^3*B*(K+M)) (8^2/2*M) (l^3)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ (3:ℕ)))
          (by positivity))

/-- On each slice up to size 90, the exponential gap has a common
second-order coefficient and a uniform fourth-order error in the replication. -/
theorem local_exp : ∃ C : ℝ, 0 < C ∧
    ∀ (α : Type u) [Fintype α] [DecidableEq α] (D : Family α) (s : ℕ),
    Steiner D s → 2 ≤ Real.log (rep α s) → 180 ≤ Fintype.card α →
    ∀ k : ℕ, k ≤ 90 → ∀ a : ℝ, 0 ≤ a → a ≤ (8 * Real.log (rep α s))/rep α s →
    a * (1+(k:ℝ))^2 ≤ 1 →
    |avg k (fun E => Real.exp (a * saving D s E)) - Real.exp (a * avg k (saving D s))
      - (a^2 * tau α s / 2) * (k.choose 3 : ℝ)| ≤
      C * (Real.log (rep α s))^3 / (rep α s)^4 := by
  refine ⟨10*8^3*91^2*(91^3 + 9*91^12) + 8^2/2*(9*91^12), by positivity, ?_⟩
  intro α _ _ D s hd hlog hn k hk a ha hu hab
  have hk' : k ≤ Fintype.card α := by omega
  have hf (E : Finset α) (he : E ∈ full α k) :
      0 ≤ saving D s E ∧ saving D s E ≤ (1+(k:ℝ))^2 := by
    obtain ⟨h₁,h₂⟩ := saving_bounds D s hd E
    rw [(mem_powersetCard.mp he).2] at h₂
    exact ⟨h₁,h₂.trans (choose_major k k 2 le_rfl)⟩
  obtain ⟨hv,he⟩ := exp_avg_variance k hk' (saving D s) ((1+(k:ℝ))^2) a
    ha (by positivity) hab hf
  have hr : 1 ≤ rep α s := by
    have hs : (3:ℝ) ≤ s := by exact_mod_cast hd.small
    exact (show (1:ℝ) ≤ s by linarith).trans (rep_ge D s hd)
  have hx : 1+(k:ℝ) ≤ 91 := by
    have hk90 : (k:ℝ) ≤ 90 := by exact_mod_cast hk
    linarith
  have hp (j : ℕ) : (1+(k:ℝ))^j ≤ 91^j := pow_le_pow_left₀ (by positivity) hx j
  refine exp_transfer (B := 91^2) (K := 91^3) (M := 9*91^12)
    hr (by linarith) ha hu (by positivity) (hp 2) (by positivity)
    ((choose_major k k 3 le_rfl).trans (hp 3)) (tau_bounds D s hd).2
    (by positivity) hv ?_ he
  exact (saving_variance D s hd k (by omega)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hp 12) (by norm_num))
      (sq_nonneg _))

end SteinerTime

#print axioms SteinerTime.local_exp
