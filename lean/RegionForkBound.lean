import RegionDefs
import SketchPolynomial

namespace SketchRegion
open SketchLimit

private theorem fork_polynomial {p : ℝ} {k : ℕ} (hp : 0 < p) (hp1 : p < 1)
    (hk : 0 < k) (hroot : 1 ≤ (p^3)^k * (1 + (k:ℝ) * (1 + p^3))) :
    (1 + p^(2*k+4)) * (1 - p^3 + 2*(p^3)^(k+1)) ≤ 2*p^(2*k+1) * (1+p^3) := by
  by_cases hk2 : 2 ≤ k
  · rw [← pow_mul] at hroot
    rw [← pow_mul, show 3*(k+1) = 3*k+3 by omega]
    exact sub_nonneg.mp (polynomial hk2 hp hp1 hroot)
  · have hk1 : k = 1 := by omega
    subst k
    norm_num at hroot ⊢
    have hlow : 0 ≤ 2*(p^3)^3 + (p^3)^2 + 2*p^3 - 1 := by
      linarith only [hroot, pow_pos hp 9]
    have hhigh : p^3 ≤ 1 := pow_le_one₀ hp.le hp1.le
    linarith only [mul_nonneg (sub_nonneg.mpr hhigh) hlow]

private theorem fork_shorten {t a : ℝ} {d s u : ℕ} (ht : 0 < t) (ht1 : t < 1)
    (hs : s ≤ u) (hu : a^2 * (1+t^u)^2 ≤ 4*t^(2*d+u)) :
    a^2 * (1+t^s)^2 ≤ 4*t^(2*d+s) := by
  have hsu : t^u ≤ t^s := pow_le_pow_of_le_one ht.le ht1.le hs
  have hprod : t^s * t^u ≤ 1 := by
    rw [← pow_add]
    exact pow_le_one₀ ht.le ht1.le
  have h : (1+t^s)^2 * t^u ≤ (1+t^u)^2 * t^s := by
    linarith only [mul_nonneg (sub_nonneg.mpr hsu) (sub_nonneg.mpr hprod)]
  apply le_of_mul_le_mul_right _ (pow_pos ht u)
  calc
    _ = a^2 * ((1+t^s)^2 * t^u) := mul_assoc _ _ _
    _ ≤ a^2 * ((1+t^u)^2 * t^s) := mul_le_mul_of_nonneg_left h (sq_nonneg a)
    _ = a^2 * (1+t^u)^2 * t^s := (mul_assoc _ _ _).symm
    _ ≤ 4*t^(2*d+u) * t^s := mul_le_mul_of_nonneg_right hu (pow_pos ht s).le
    _ = _ := by rw [pow_add t (2*d) u, pow_add t (2*d) s]; ring

theorem fork_bound {t : ℝ} {d s k : ℕ} (ht : 0 < t) (ht1 : t < 1) (hk : 0 < k)
    (hroot : 1 ≤ t^k*(1+(k:ℝ)*(1+t))) (hd : 3*d+1 ≤ k) (hs : d+s ≤ k+1) :
    ((1-t+2*t^(k+1))/(1+t))^2 * (1+t^s)^2 ≤ 4*t^(2*d+s) := by
  have hc : Continuous (fun p : ℝ => p^3) := continuous_id.pow 3
  obtain ⟨p, ⟨hp0, hp1⟩, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    hc.continuousOn (show t ∈ Set.Icc ((0:ℝ)^3) ((1:ℝ)^3) by simpa using And.intro ht.le ht1.le)
  change p^3 = t at he
  subst t
  have hp : 0 < p := lt_of_le_of_ne hp0 (by rintro rfl; norm_num at ht)
  have hplt : p < 1 := lt_of_le_of_ne hp1 (by rintro rfl; norm_num at ht1)
  let u := k+1-d
  apply fork_shorten ht ht1 (show s ≤ u by unfold u; omega)
  have hden : (p^3)^u ≤ p^(2*k+4) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hp.le hp1 (by unfold u; omega)
  have hnum : (p^(2*k+1))^2 ≤ (p^3)^(2*d+u) := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one hp.le hp1 (by unfold u; omega)
  have hpos : 0 ≤ 1-p^3+2*(p^3)^(k+1) :=
    add_nonneg (sub_nonneg.mpr ht1.le) (by positivity)
  have hb : (1-p^3+2*(p^3)^(k+1))/(1+p^3) * (1+(p^3)^u) ≤ 2*p^(2*k+1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (1+(p^3)^u)]
    exact (mul_le_mul_of_nonneg_right (add_le_add_right hden 1) hpos).trans
      (fork_polynomial hp hplt hk hroot)
  rw [← mul_pow]
  calc
    _ ≤ (2*p^(2*k+1))^2 := pow_le_pow_left₀ (by positivity) hb 2
    _ = 4*(p^(2*k+1))^2 := by rw [mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hnum (by norm_num)

end SketchRegion
