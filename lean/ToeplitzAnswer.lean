import ToeplitzEntropy
import Mathlib.Data.Nat.Log

noncomputable section
namespace ToeplitzBits

def width (h : ℕ) : ℕ := ⌊(h : ℝ) * Real.logb 2 h⌋₊
def layers (h : ℕ) : ℕ := if 2 ≤ h then Nat.log 4 (h/2) + 1 else 0

private theorem powers {h : ℕ} (hh : 1 ≤ h) :
    (2 : ℕ) ^ layers h ≤ h ∧ h ≤ 2 ^ (3 * layers h) ∧
      ∀ i : Fin (layers h), 2 * Q i.val ≤ h := by
  by_cases h2 : 2 ≤ h
  · let a := Nat.log 4 (h/2)
    have hj : layers h = a + 1 := ite_eq_left h2
    have h₁ : 4^a ≤ h/2 := Nat.pow_log_le_self _ (by omega)
    have h₂ : h/2 < 4^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [hj]
    refine ⟨?_,?_,?_⟩
    · rw [pow_succ]
      have h₃ : 2^a ≤ 4^a := Nat.pow_le_pow_left (by decide) a
      omega
    · have e : 2*4^(a+1) = 2^(2*(a+1)+1) := by rw [pow_succ 2, pow_mul]; exact mul_comm 2 _
      have h₃ : 2^(2*(a+1)+1) ≤ 2^(3*(a+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · intro i
      have hw : Q i.val ≤ 4^a := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt)
      omega
  · have he : h = 1 := by omega
    subst h
    simp [layers]

theorem layout {h : ℕ} (hh : 1 ≤ h) :
    Fit h (layers h) (width h) ∧ Real.logb 2 h ≤ 3 * (layers h : ℝ) := by
  obtain ⟨lo,hi,sm⟩ := powers hh
  have he : (0:ℝ) < h := by positivity
  have lo' : (2:ℝ) ^ layers h ≤ h := by exact_mod_cast lo
  have hi' : (h:ℝ) ≤ 2 ^ (3 * layers h) := by exact_mod_cast hi
  have hlo := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) lo'
  have hhi := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) he hi'
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] at hlo hhi
  refine ⟨⟨Nat.le_floor ?_,sm⟩,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hlo he.le
  · exact_mod_cast hhi

/-- Conjecture 1 with explicit constants, base two, and the width rounded
down. One fixed diagonal string works for every input at this height. -/
theorem fixed_matrix (h : ℕ) (hh : 1 ≤ h) :
    (h : ℝ) * Real.logb 2 h / 12 ≤
      entropy (response h (width h) (binary h (layers h))) := by
  obtain ⟨F,hl⟩ := layout hh
  refine le_trans ?_ (entropy_slots F)
  have hm : (h:ℝ) * layers h ≤ 4 * (Fintype.card (Slot h (layers h)) : ℝ) := by
    exact_mod_cast many_slots F
  nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ h)]

theorem conjecture_one :
    ∃ α γ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ h : ℕ, 1 ≤ h → ∃ u : ℤ → Bool,
        γ * h * Real.logb 2 h ≤ entropy (response h ⌊α * h * Real.logb 2 h⌋₊ u) := by
  refine ⟨1, 1/12, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro h hh
  refine ⟨binary h (layers h),?_⟩
  rw [one_mul]
  exact (by ring : (1:ℝ)/12*h*Real.logb 2 h = h*Real.logb 2 h/12).le.trans (fixed_matrix h hh)

end ToeplitzBits

#print axioms ToeplitzBits.width
#print axioms ToeplitzBits.layers
#print axioms ToeplitzBits.layout
#print axioms ToeplitzBits.fixed_matrix
#print axioms ToeplitzBits.conjecture_one
