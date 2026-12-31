import RecordScale
import RecordHarmonic

/-! A uniform, explicit window around the Euler-corrected peak. -/
noncomputable section
open Real
namespace ForestPeak

def prediction (s : ℝ) : ℝ := s + log s + eulerMascheroniConstant

def radius (s : ℝ) : ℝ := 2*(17+3*log s)*(26+log s)/s

theorem radius_pos {s : ℝ} (hs : 1 ≤ s) : 0 < radius s := by
  have hp : 0 < s := by linarith
  have hl := Real.log_nonneg hs
  unfold radius
  positivity

theorem loss_upper {n j : ℕ} {s : ℝ} (h : IsMode n j) (hs : 1 ≤ s) (e : s^2 = n) :
    2*loss (n : ℝ)⁻¹ j ≤ s*radius s := by
  have hp : 0 < s := by linarith
  have hj := mode_scale h hs e
  have hlog : log ((j : ℝ)+2) - log s ≤ 5 := by
    have ht := log_tangent (by positivity : 0 < (j : ℝ)+2) hp
    exact le_of_mul_le_mul_left (by linarith) hp
  have hb : harm j ≤ log s+5 := by
    linarith only [harm_log_upper j, hlog, eulerMascheroniConstant_lt_two_thirds]
  have hb₀ := harm_nonneg j
  have hu : 1+harm j+(j : ℝ)*((j : ℝ)+1)*(n : ℝ)⁻¹ ≤ 26+log s := by
    linarith only [mode_ratio h hs e, hb]
  have hq : 2+3*harm j ≤ 17+3*log s := by linarith
  have hl := Real.log_nonneg hs
  have hn := mul_le_mul hq hu (by positivity) (by positivity)
  rw [radius, mul_div_cancel₀ _ hp.ne', loss]
  linarith only [hn]

theorem upper_error {n j : ℕ} {s : ℝ} (h : IsMode n j) (hs : 1 ≤ s) (e : s^2 = n) :
    s*((j : ℝ)-prediction s) < 2*loss (n : ℝ)⁻¹ j := by
  have hp : 0 < s := by linarith
  have h₁ := left_square h e
  have h₂ := harm_log_upper (j-1)
  rw [Nat.cast_sub h.1, Nat.cast_one, show (j : ℝ)-1+2 = (j : ℝ)+1 by ring] at h₂
  have h₃ := log_tangent (by positivity : 0 < (j : ℝ)+1) hp
  have h₄ : (j : ℝ)-1-harm (j-1)-s ≤ harm (j-1)+(harm (j-1))^2 := by
    rcases le_total ((j : ℝ)-1-harm (j-1)-s) 0 with ht | ht
    · exact ht.trans (add_nonneg (harm_nonneg _) (sq_nonneg _))
    exact (le_mul_of_one_le_left ht hs).trans h₁
  unfold prediction
  linarith only [h₁, mul_lt_mul_of_pos_left h₂ hp, h₃, h₄, loss_lower n j]

theorem lower_error {n j : ℕ} {s : ℝ} (h : IsMode n j) (hs : 1 ≤ s) (e : s^2 = n) :
    s*(prediction s-1-j) < 2*loss (n : ℝ)⁻¹ j := by
  have hp : 0 < s := by linarith
  have h₁ := right_square h hs e
  have h₂ := harm_log_lower j
  have h₃ := log_tangent hp (by positivity : 0 < (j : ℝ)+1)
  have h₄ : s*(log s-log ((j : ℝ)+1)) ≤ loss (n : ℝ)⁻¹ j := by
    rcases le_total (log s-log ((j : ℝ)+1)) 0 with ht | ht
    · exact (mul_nonpos_of_nonneg_of_nonpos hp.le ht).trans (loss_nonneg n j)
    have h₅ : log s-log ((j : ℝ)+1) ≤ s-j+harm j := by
      linarith only [h₃, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ht, harm_nonneg j]
    exact (mul_le_mul_of_nonneg_left h₅ hp.le).trans h₁
  unfold prediction
  linarith only [h₁, mul_lt_mul_of_pos_left h₂ hp, h₄]

theorem mode_window {n j : ℕ} {s : ℝ} (h : IsMode n j) (hs : 1 ≤ s) (e : s^2 = n) :
    prediction s - 1 - radius s < j ∧ (j : ℝ) < prediction s + radius s := by
  have hp : 0 < s := by linarith
  have hl := (lower_error h hs e).trans_le (loss_upper h hs e)
  have hu := (upper_error h hs e).trans_le (loss_upper h hs e)
  constructor
  · exact lt_of_mul_lt_mul_left (by linarith only [hl]) hp.le
  exact lt_of_mul_lt_mul_left (by linarith only [hu]) hp.le

end ForestPeak
