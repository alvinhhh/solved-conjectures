import RegionDefs

open SketchLimit
namespace SketchRegion

private theorem bias_ratio {a s x z : ℝ} (ha : 0 < 1 - a) (hs : (1-a)*s = a)
    (hs0 : 0 ≤ s) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : (1-2*a)*x ≤ z) (hzx : (1-2*a)*z ≤ x) :
    -s ≤ (x-z)/(x+z) ∧ (x-z)/(x+z) ≤ s ∧ (x-z)/(x+z)*(x+z) = x-z := by
  rcases (add_nonneg hx hz).eq_or_lt with he | hp
  · have hd : x-z = 0 := by linarith
    simp [hd, hs0]
  have hm : (1-a)*(s*(x+z)) = a*(x+z) := by rw [← mul_assoc, hs]
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_, div_mul_cancel₀ _ hp.ne'⟩
  · apply le_of_mul_le_mul_left _ ha
    linarith only [hm, hzx]
  · apply le_of_mul_le_mul_left _ ha
    linarith only [hm, hxz]

theorem bias_weights {k : ℕ} {a b : ℝ} (hg : Gate k a b)
    {V : Type} [AddCommGroup V] [Module Bit V] (c : V) (Q : V → ℝ)
    (hq : ∀ y, 0 ≤ Q y) (hb : ∀ y, beta a b * Q y ≤ Q (y+c)) :
    ∃ (R : ℝ) (D U T : V → ℝ), (∀ y, 0 ≤ D y ∧ D y ≤ 1-R) ∧
    (∀ y, 0 ≤ U y ∧ 0 ≤ T y ∧ U y + U (y+c) = R ∧ T y + T (y+c) = R) ∧
    (∀ P : V → ℝ, ∀ y, (1-R-D y)*P y + D (y+c)*P (y+c) + ((1-a)*U y+a*T y)*(P y+P (y+c)) = step a c P y) ∧
    ∀ y, (1-R-D y)*Q y + D (y+c)*Q (y+c) + ((1-b)*U y+b*T y)*(Q y+Q (y+c)) = step b c Q y := by
  obtain ⟨ha, hab, hb2, _⟩ := hg
  have ha1 : 0 < 1-a := by linarith
  have hba := sub_nonneg.mpr hab.le
  have hb0 := (ha.trans hab).le
  have hb1 : 0 ≤ 1-b := by linarith
  have hcc : c+c = 0 := by
    have h : (1:Bit)+1 = 0 := by decide
    simpa [add_smul] using congrArg (fun r : Bit => r • c) h
  have shift (y : V) : y+c+c = y := by rw [add_assoc, hcc, add_zero]
  let s := a/(1-a)
  have hs : (1-a)*s = a := mul_div_cancel₀ _ ha1.ne'
  have hs0 : 0 ≤ s := div_nonneg ha.le ha1.le
  let v (y : V) := (Q y-Q (y+c))/(Q y+Q (y+c))
  have hv (y : V) : v (y+c) = -v y := by
    dsimp [v]
    rw [shift, add_comm (Q (y+c)), ← neg_sub (Q y), neg_div]
  have bounds (y : V) :
      -s ≤ v y ∧ v y ≤ s ∧ v y * (Q y+Q (y+c)) = Q y-Q (y+c) := by
    have h := hb (y+c)
    rw [shift] at h
    exact bias_ratio ha1 hs hs0 (hq y) (hq (y+c)) (hb y) h
  refine ⟨2*(1-b)*s, fun y => (b-a)*(s+v y), fun y => (2*(1-b)*s)/2 + b*v y,
    fun y => (2*(1-b)*s)/2 - (1-b)*v y, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨hl, hu, _⟩ := bounds y
    refine ⟨mul_nonneg hba (by linarith only [hl]), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hu hba, hs, hb2, hab]
  · intro y
    obtain ⟨hl, hu, _⟩ := bounds y
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left hl hb0, mul_le_mul_of_nonneg_right hb2.le hs0]
    · linarith only [mul_le_mul_of_nonneg_left hu hb1]
    · simp only [hv]
      ring
    · simp only [hv]
      ring
  · intro P y
    simp only [hv, step]
    have hm := congrArg (fun t : ℝ => t * (P y-P (y+c))) hs
    linarith only [hm]
  · intro y
    simp only [hv, step]
    have hm := congrArg (fun t : ℝ => t * (Q y-Q (y+c))) hs
    have hn := congrArg (fun t : ℝ => (b-a) * t) (bounds y).2.2
    linarith only [hm, hn]

end SketchRegion
