import ElephantMix

open MeasureTheory Real Elephant.Inversion Finset
noncomputable section
namespace Elephant.Interpolation

theorem coeff_formula {a b : ℝ} (hab : a*(1+2*b) = 1) (i : ℕ) :
    coeff a i = a * ((1+b) + b * (-1)^i) := by
  rw [coeff, neg_one_pow_eq_ite]
  split <;> linarith only [hab]

theorem Balanced.full {a b : ℝ} {M : SeqR} (h : Balanced b M)
    (hab : a*(1+2*b) = 1) (n : ℕ) :
    (n*a+1) * M n = ∑ i ∈ range (n+1), coeff a i * M i * M (n-i) := by
  have he : (∑ i ∈ range (n+1), coeff a i * M i * M (n-i)) =
      a * ((1+b) * (∑ i ∈ range (n+1), M i * M (n-i)) +
      b * (∑ i ∈ range (n+1), flipSeq M i * M (n-i))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_formula hab, flipSeq]
    ring
  rw [he]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have h' := h n
  simp only [nonlinear, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mix] at h'
  field_simp at h'
  linear_combination a * h' - M n * hab

theorem Balanced.step {a b : ℝ} {M : SeqR} (h : Balanced b M)
    (hab : a*(1+2*b) = 1) (hz : M 0 = 1) (n : ℕ) (hn : 2 ≤ n) :
    (n*a-coeff a n)*M n = ∑ i ∈ Ico 1 n, coeff a i * M i * M (n-i) := by
  have he := h.full hab n
  rw [sum_range_succ, ← sum_range_add_sum_Ico _ (by omega : 1 ≤ n),
    sum_range_one, Nat.sub_self, Nat.sub_zero, hz, show coeff a 0 = 1 by simp [coeff]] at he
  linarith only [he]

theorem GLRS.unique_scaled {a b : ℝ} {M m : SeqR} (hm : GLRS a m)
    (ha : 3/4 ≤ a) (ha' : a ≤ 1) (hab : a*(1+2*b) = 1)
    (h : Balanced b M) (hz : M 0 = 1) (n : ℕ) : M n = m n * M 1 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hc : coeff a n ≤ 1 := by unfold coeff; split <;> linarith
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hp : 0 < n*a - coeff a n := by nlinarith
      apply mul_left_cancel₀ hp.ne'
      rw [h.step hab hz n hn, ← mul_assoc, hm.step n hn, Finset.sum_mul]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi1,hin⟩ := mem_Ico.mp hi
      rw [ih i hin, ih (n-i) (by omega)]
      calc
        _ = coeff a i * m i * m (n-i) * (M 1 ^ i * M 1 ^ (n-i)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hin.le]
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> simp [hz, hm.zero, hm.one]

theorem GLRS.scaled {a b : ℝ} {F m : SeqR} (hm : GLRS a m)
    (ha : 3/4 ≤ a) (ha' : a ≤ 1) (hab : a*(1+2*b) = 1)
    (hb : 0 ≤ b) (hs : Solves (rhs b F) F) (hp : 0 < total b F 1) :
    ∀ n : ℕ, total b F n = m n / (1/total b F 1)^n := by
  obtain ⟨hz,h⟩ := hs.normalize hb hp
  intro n
  rw [hm.unique_scaled ha ha' hab h hz, one_div, inv_pow, div_inv_eq_mul]

end Elephant.Interpolation

#print axioms Elephant.Interpolation.GLRS.scaled
