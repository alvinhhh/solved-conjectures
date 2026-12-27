import TVSlack

/-!
# The simultaneous least integer representation for every member of the family
-/

namespace ThreeVote.Family

variable {d : ℤ}

def firstWeight (d : ℤ) := p d * a d
def secondWeight (d : ℤ) := p d ^ 3 + b d + 2
def thirdWeight (d : ℤ) := p d ^ 2

theorem fits_integer (hd : 2 ≤ d) :
    fits d (firstWeight d) (secondWeight d) (thirdWeight d) 1 := by
  intro x y z h
  obtain ⟨hp,hb,_⟩ := parameters hd
  have hy := h.2.2.1
  have hy' := h.2.2.2.1
  have hp0 : 0 < p d := by omega
  have hb0 : 0 < b d := by omega
  have eq := integer_identity d x y z
  have bd : b d = d * p d - 1 := rfl
  simp only [Int.cast_id, firstWeight, secondWeight, thirdWeight]
  constructor
  · intro hw
    apply le_of_mul_le_mul_left _ hb0
    rw [← eq]
    nlinarith only [mul_le_mul_of_nonneg_left hw hp0.le, hy', bd]
  · intro hl
    have ls := (score_gap hd h).resolve_right (not_le.mpr hl)
    have sl := mul_nonpos_of_nonneg_of_nonpos hp0.le ls
    have step : p d * a d * x + (p d ^ 3 + b d + 2) * y + p d ^ 2 * z < 1 := by
      apply lt_of_mul_lt_mul_left _ hb0.le
      rw [← eq]
      linarith
    omega

private theorem obstruction (hd : 2 ≤ d) (w : ℤ) :
    d * w ≠ p d * b d := by
  intro eq
  have h : d * (p d ^ 2 - 1 - w) = 1 := by
    unfold b p at eq
    unfold p
    linear_combination -eq
  by_cases ht : 0 < p d ^ 2 - 1 - w
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ p d ^ 2 - 1 - w by omega)
      (show 0 ≤ d by omega)
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d by omega) (not_lt.mp ht)
    omega

private theorem one_column {c₁ c₂ c₃ r s t : ℤ}
    (h₁ : c₂ ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : c₂ ≤ c₃)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (h : 1 ≤ r+s+t) :
    c₂ ≤ c₁*r + c₂*s + c₃*t := by
  nlinarith only [mul_le_mul_of_nonneg_right h₁ hr,
    mul_le_mul_of_nonneg_right h₃ ht, mul_le_mul_of_nonneg_left h h₂]

theorem least_integer (hd : 2 ≤ d) {u v w q : ℤ} (h : fits d u v w q) :
    firstWeight d ≤ u ∧ secondWeight d ≤ v ∧ thirdWeight d ≤ w ∧ 1 ≤ q ∧
    (firstWeight d = u → secondWeight d = v → thirdWeight d = w → q = 1) := by
  obtain ⟨q₀,h₁,h₂,h₃⟩ := tests hd h
  simp only [Int.cast_id] at h₁ h₂ h₃
  let r := (1-p d)*u + v + f d*w - 1
  let s := u + (1-b d)*v + f d*w - 1
  let t := u + v - ell d*w - 1
  have hr : 0 ≤ r := by unfold r; omega
  have hs : 0 ≤ s := by unfold s; omega
  have ht : 0 ≤ t := by unfold t; omega
  have er : r = (1-(p d : ℤ))*u + v + f d*w - 1 := rfl
  have es : s = u + (1-(b d : ℤ))*v + f d*w - 1 := rfl
  have et : t = u + v - ell d*w - 1 := rfl
  obtain ⟨e₁,e₂,e₃⟩ := slack_expansion d u v w r s t er es et
  simp only [Int.cast_id] at e₁ e₂ e₃
  have hsum : 1 ≤ r+s+t := by
    by_contra! hn
    rw [show r=0 by omega, show s=0 by omega, show t=0 by omega] at e₃
    exact obstruction hd w (by simpa using e₃)
  obtain ⟨hl,hm,hm',hj,hf,hg⟩ := column_bounds hd
  obtain ⟨hp,hb,ha,_⟩ := parameters hd
  have dx : d * firstWeight d = b d * a d + a d := by
    unfold firstWeight b
    ring
  have dy : d * secondWeight d = p d * a d + middle d := by
    unfold secondWeight middle ell a b p
    ring
  have dz : d * thirdWeight d = p d * b d + p d := by
    unfold thirdWeight b
    ring
  have dp : 0 < d := by omega
  refine ⟨le_of_mul_le_mul_left ?_ dp,le_of_mul_le_mul_left ?_ dp,
    le_of_mul_le_mul_left ?_ dp,q₀,?_⟩
  · rw [dx,e₁]
    linarith only [one_column hl (by omega) hf hr ht hsum]
  · rw [dy,e₂]
    linarith only [one_column hm' hm.le hg hr ht hsum]
  · rw [dz,e₃]
    linarith only [one_column hb.le (by omega) hj hr ht hsum]
  · rintro rfl rfl rfl
    have eq : (1-p d)*firstWeight d + secondWeight d + f d*thirdWeight d = 1 := by
      unfold firstWeight secondWeight thirdWeight f a ell b p
      ring
    omega

end ThreeVote.Family

#print axioms ThreeVote.Family.fits_integer
#print axioms ThreeVote.Family.least_integer
