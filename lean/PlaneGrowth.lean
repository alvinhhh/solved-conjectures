import PlaneBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SteinerTime
open Filter

private theorem log_monomial (c : ℝ) (m : ℕ) :
    ∀ᶠ r : ℝ in atTop, c * Real.log r ^ m ≤ r := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop
      (((m+1).factorial : ℝ) * |c|))] with r hr h
  have hf : 0 < ((m+1).factorial : ℝ) := by positivity
  have hl : 0 ≤ Real.log r := le_trans (by positivity) h
  calc
    c * Real.log r ^ m ≤ |c| * Real.log r ^ m :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hl _)
    _ ≤ Real.log r ^ (m+1) / ((m+1).factorial : ℝ) := by
      apply (le_div_iff₀ hf).2
      rw [pow_succ]
      calc
        _ = Real.log r ^ m * (((m+1).factorial : ℝ) * |c|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg hl _)
    _ ≤ Real.exp (Real.log r) := Real.pow_div_factorial_le_exp (Real.log r) hl (m+1)
    _ = r := Real.exp_log hr

private theorem log_product (a : ℝ) (p q : ℕ) :
    ∀ᶠ r : ℝ in atTop, a * (8 * Real.log r)^p * (67 * Real.log r)^q ≤ r := by
  filter_upwards [log_monomial (a * 8^p * 67^q) (p+q)] with r h
  rw [mul_pow, mul_pow]
  rw [pow_add] at h
  exact le_trans (le_of_eq (by ring)) h

private theorem last_bound {x y r : ℝ} (hr : 0 < r)
    (h₁ : 4 * x^10 * y^20 ≤ r) (h₂ : 90 * x * y^11 ≤ r) :
    2 * ((x / r) * y^2)^10 + 45 * (x / r) * (y^11 / r^9) ≤ 1/r^9 := by
  field_simp
  linarith only [h₁, h₂]

theorem growth : ∃ R : ℝ, 2 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ n : ℕ, 2*r < (n:ℝ) →
    (n:ℝ) ≤ r^2 → 2 ≤ Real.log r ∧ 180 ≤ n ∧ 0 ≤ leftEnd n r ∧
    leftEnd n r ≤ rightEnd r ∧ (n:ℝ) * Real.exp (-leftEnd n r) = 5 * Real.log r ∧
    ∃ K : ℕ, 90 ≤ K ∧ K < n ∧ 64 * Real.log r ≤ (K:ℝ) ∧
      (8 * Real.log r / r) * (2+(K:ℝ))^2 ≤ 1 ∧
      (8 * Real.log r / r) * (10 * (2+(K:ℝ))^10) ≤ 1 ∧
      2 * ((8 * Real.log r / r) * (2+(K:ℝ))^2)^10 +
        45 * (8 * Real.log r / r) * ((2+(K:ℝ))^11 / r^9) ≤ 1/r^9 := by
  have hall : ∀ᶠ r : ℝ in atTop, 90 ≤ r ∧ 2 ≤ Real.log r ∧ 67 * Real.log r ≤ r ∧
      8 * Real.log r * (67 * Real.log r)^2 ≤ r ∧
      10 * (8 * Real.log r) * (67 * Real.log r)^10 ≤ r ∧
      4 * (8 * Real.log r)^10 * (67 * Real.log r)^20 ≤ r ∧
      90 * (8 * Real.log r) * (67 * Real.log r)^11 ≤ r := by
    filter_upwards [eventually_ge_atTop (90 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      log_monomial 67 1, log_product 1 1 2, log_product 10 1 10,
      log_product 4 10 20, log_product 90 1 11] with r hr hl h h₂ h₁₀ h₂₀ h₁₁
    simp only [pow_one, one_mul] at h h₂ h₁₀ h₁₁
    exact ⟨hr, hl, h, h₂, h₁₀, h₂₀, h₁₁⟩
  obtain ⟨R, hR⟩ := eventually_atTop.1 hall
  refine ⟨R, le_trans (by norm_num : (2 : ℝ) ≤ 90) (hR R le_rfl).1, ?_⟩
  intro r hRr n hn hn'
  obtain ⟨hr, hl, h, h₂, h₁₀, h₂₀, h₁₁⟩ := hR r hRr
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < Real.log r := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hd : 0 < 5 * Real.log r := by positivity
  have ht : 0 < (n:ℝ) / (5 * Real.log r) := div_pos hn0 hd
  refine ⟨hl, ?_, ?_, ?_, ?_, ?_⟩
  · have : (180:ℝ) ≤ (n:ℝ) := by linarith
    exact_mod_cast this
  · exact Real.log_nonneg ((one_le_div hd).2 (by linarith))
  · have hu : (n:ℝ) / (5 * Real.log r) ≤ r^2 :=
      (div_le_self hn0.le (by linarith : 1 ≤ 5 * Real.log r)).trans hn'
    have hb := Real.log_le_log ht hu
    rw [Real.log_pow] at hb
    unfold leftEnd rightEnd
    norm_num at hb
    linarith
  · unfold leftEnd
    rw [Real.exp_neg, Real.exp_log ht]
    field_simp
  · let K : ℕ := ⌈64 * Real.log r⌉₊
    have hlo : 64 * Real.log r ≤ (K:ℝ) := Nat.le_ceil _
    have hhi : (K:ℝ) < 64 * Real.log r + 1 := Nat.ceil_lt_add_one (by positivity)
    have hy : 2 + (K:ℝ) ≤ 67 * Real.log r := by linarith
    have hk : (90:ℝ) ≤ (K:ℝ) := by linarith
    have hkn : (K:ℝ) < (n:ℝ) := by linarith
    refine ⟨K, by exact_mod_cast hk, by exact_mod_cast hkn, hlo, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hr0, one_mul]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 2)
        (by positivity)).trans h₂
    · rw [div_mul_eq_mul_div, div_le_iff₀ hr0, one_mul, mul_left_comm, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 10)
        (by positivity)).trans h₁₀
    · apply last_bound hr0
      · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 20)
          (by positivity)).trans h₂₀
      · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 11)
          (by positivity)).trans h₁₁

end SteinerTime

#print axioms SteinerTime.growth
