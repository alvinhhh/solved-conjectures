import TrapPrizes

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
namespace RootGame

def neat (a : ℝ) := 4*a/(1+4*a^2)
def lim (a : ℝ) := a/(1+4*a^2)
def trapRatio : ℝ := 134/125

theorem neat_props {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/2) :
    0 ≤ neat a ∧ neat a ≤ 1 ∧ 2*neat a*a ≤ 1 ∧
    a*(1-neat a*a) = lim a ∧ neat a / 4 = lim a := by
  have den : 0 < 1+4*a^2 := by linarith only [sq_nonneg a]
  unfold neat lim
  refine ⟨div_nonneg (by linarith) den.le, ?_, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ den).2
    linarith only [sq_nonneg (1-2*a)]
  · rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_iff₀ den).2
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1/2+a by linarith)]
  · field_simp
    ring
  · ring

theorem neat_cap {a s r : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/2)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (avoid : s ≤ a ∨ r = 1) :
    s * (1 - (neat a * s + (1-neat a)*r)) ≤ lim a := by
  obtain ⟨np,nu,tw,eq,four⟩ := neat_props ha hu
  rcases avoid with e | e
  · exact (capped (neat a) 1 a hs e np
      (by linarith only [mul_nonneg (sub_nonneg.mpr nu) hr]) tw).trans_eq eq
  · rw [e, ← four]
    linarith only [mul_nonneg np (sq_nonneg (2*s-1))]

theorem neat_large {a : ℝ} (ha : 6/25 ≤ a) (hu : a ≤ 1/2) :
    lim a ≤ trapRatio*(a*(1-a)) := by
  have c : 0 ≤ -4*a^2+(76/25)*a-169/625 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu),ha]
  have lower : 1 ≤ trapRatio*(1-a)*(1+4*a^2) := by
    unfold trapRatio
    linarith only [mul_nonneg (sub_nonneg.mpr ha) c]
  unfold lim
  apply (div_le_iff₀ (show 0 < 1+4*a^2 by linarith only [sq_nonneg a])).2
  linarith only [mul_le_mul_of_nonneg_left lower (show 0 ≤ a by linarith only [ha])]

theorem cubic {a : ℝ} (hu : a ≤ 6/25) :
    21/10 + a / (1-2*a) ≤ 2*trapRatio*(1+4*a^2) := by
  have h₁ : 0 ≤ 100/27 - 20*(a-1/12) := by linarith only [hu]
  have h₂ : 0 ≤ 5360 - 21440*(a-1/12) := by linarith only [hu]
  rw [add_comm, ← le_sub_iff_add_le]
  apply (div_le_iff₀ (show 0 < 1-2*a by linarith only [hu])).2
  unfold trapRatio
  linarith only [h₁, mul_nonneg h₂ (sq_nonneg (a-1/12))]

theorem neat_three {a b c : ℝ} (ha : 0 < a) (hu : a ≤ 6/25)
    (hb : (10/11)*a ≤ b) (hc : 1-2*a ≤ c) :
    lim a ≤ trapRatio * (2 / (1/a + 1/b + 1/c)) := by
  have bp : 0 < b := by linarith only [hb, ha]
  have cp : 0 < c := by linarith only [hc,hu]
  have sa : a*(1/a) = 1 := by field_simp
  have sb : a*(1/b) ≤ 11/10 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_iff₀ bp).2 (by linarith only [hb])
  have sc : a*(1/c) ≤ a/(1-2*a) := by
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left ha.le (by linarith only [hu]) hc
  have bound : a*(1/a+1/b+1/c) ≤ 2*trapRatio*(1+4*a^2) := by
    linarith only [sa,sb,sc,cubic hu]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (show 0 < 1/a+1/b+1/c by positivity)).2
  unfold lim
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 1+4*a^2 by linarith only [sq_nonneg a])).2
  linarith only [bound]

def central (a s t r : ℝ) := 2*a*s + 2*a*t + (1 - 2*a - 2*a^2)*r

theorem left_atom {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 6/25) :
    0 ≤ 1 - 2*a - 2*a^2 := by
  linarith only [hu, mul_nonneg ha (sub_nonneg.mpr hu)]

theorem central_near {a s t r : ℝ} (ha : 0 ≤ a) (hu : a ≤ 6/25)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (choices : r = 1 ∨ (s ≤ a ∧ t = s) ∨ s ≤ (10/11)*a) :
    s * (1 - central a s t r) ≤ trapRatio * (a*(1-a)) := by
  have aa : a^2 ≤ 36/625 := by
    linarith only [mul_nonneg ha (sub_nonneg.mpr hu), hu]
  have ax := mul_nonneg (left_atom ha hu) hr
  have at' := mul_nonneg ha ht
  unfold central trapRatio
  rcases choices with h | ⟨h,e⟩ | h
  · rw [h]
    have near : (1+a)^2/2 ≤ 134/125 * (1-a) := by linarith only [aa, hu]
    linarith only [mul_nonneg ha (sq_nonneg (1+a-2*s)),
      mul_nonneg hs at', mul_le_mul_of_nonneg_left near ha]
  · rw [e]
    refine (capped (4*a) 1 a hs h (by linarith only [ha])
        (by linarith only [ax]) (by linarith only [aa])).trans ?_
    have gap : 1 - 4*a^2 ≤ 134/125 * (1-a) := by
      linarith only [sq_nonneg (a-67/500)]
    linarith only [mul_le_mul_of_nonneg_left gap ha]
  · refine (capped (2*a) 1 ((10/11)*a) hs h (by linarith only [ha])
        (by linarith only [ax,at']) (by linarith only [aa])).trans ?_
    have g : 0 ≤ (6/25-a)*(134/125 - 2*(10/11)^2*(a+6/25)) :=
      mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hu])
    have gap : (10/11)*(1-2*(10/11)*a^2) ≤ 134/125 * (1-a) := by linarith only [g]
    linarith only [mul_le_mul_of_nonneg_left gap ha]

end RootGame
end
