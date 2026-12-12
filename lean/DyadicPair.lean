import DyadicModel
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace DyadicMeans

theorem permuted_facts {k : ℕ} {p : ℕ → ℝ} (h : Permuted k p) :
    Tail k p ∧ ∀ i, 0 < p i := by
  obtain ⟨σ, _, hfix, hp⟩ := h
  constructor
  · intro i hi
    rw [hp i, hfix (i + 1) hi]
  · intro i
    rw [hp i]
    exact w_pos _

private theorem perm_lt {k m j : ℕ} (σ : Equiv.Perm ℕ)
    (hfix : ∀ n, k ≤ n → σ n = n) (hkm : k ≤ m) (hj : j < m) :
    σ j < m := by
  by_contra hnot
  have hmσ : m ≤ σ j := by omega
  have heq : σ (σ j) = σ j := hfix (σ j) (le_trans hkm hmσ)
  have hjσ : σ j = j := σ.injective heq
  omega

private theorem weight_antitone {a b : ℕ} (hab : a ≤ b) : w b ≤ w a := by
  unfold w
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

private theorem weight_four {a m : ℕ} (ha : a < m) :
    4 * w (m + 1) ≤ w a := by
  have h := weight_antitone (show a + 2 ≤ m + 1 by omega)
  have heq : w (a + 2) = w a / 4 := by
    calc
      w (a + 2) = w (a + 1) / 2 := w_succ (a + 1)
      _ = (w a / 2) / 2 := by rw [w_succ]
      _ = w a / 4 := by ring
  rw [heq] at h
  linarith

private theorem weight_eight {a m : ℕ} (ha : a + 2 ≤ m) :
    8 * w (m + 1) ≤ w a := by
  have h := weight_antitone (show a + 3 ≤ m + 1 by omega)
  have heq : w (a + 3) = w a / 8 := by
    calc
      w (a + 3) = w (a + 2) / 2 := w_succ (a + 2)
      _ = (w (a + 1) / 2) / 2 := by rw [w_succ]
      _ = ((w a / 2) / 2) / 2 := by rw [w_succ]
      _ = w a / 8 := by ring
  rw [heq] at h
  linarith

theorem pair_bound {k m : ℕ} {p : ℕ → ℝ} (h : Permuted k p)
    (hm : k ≤ m) {i : ℕ} (hi : i + 2 < m) (z : ℝ) :
    target m ≤ p i * (x i - z)^2 + p (i + 1) * (x (i + 1) - z)^2 := by
  obtain ⟨σ, _, hfix, hp⟩ := h
  have ha : σ (i + 1) < m := perm_lt σ hfix hm (by omega)
  have hb : σ (i + 2) < m := perm_lt σ hfix hm hi
  have hne : σ (i + 1) ≠ σ (i + 2) := by
    intro heq
    have hij := σ.injective heq
    omega
  have hstrong : σ (i + 1) + 2 ≤ m ∨ σ (i + 2) + 2 ≤ m := by omega
  have hfour₀ : 4 * w (m + 1) ≤ p i := by
    rw [hp i]
    exact weight_four ha
  have hfour₁ : 4 * w (m + 1) ≤ p (i + 1) := by
    rw [hp (i + 1)]
    exact weight_four hb
  have hdist : x (i + 1) - z = (x i - z) + 1 := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    ring
  rcases hstrong with hs | hs
  · have height : 8 * w (m + 1) ≤ p i := by
      rw [hp i]
      exact weight_eight hs
    have h₀ := mul_le_mul_of_nonneg_right height (sq_nonneg (x i - z))
    have h₁ := mul_le_mul_of_nonneg_right hfour₁ (sq_nonneg (x (i + 1) - z))
    rw [hdist] at h₁ ⊢
    unfold target
    nlinarith only [h₀, h₁, mul_nonneg (le_of_lt (w_pos (m + 1)))
      (sq_nonneg (3 * (x i - z) + 1))]
  · have height : 8 * w (m + 1) ≤ p (i + 1) := by
      rw [hp (i + 1)]
      exact weight_eight hs
    have h₀ := mul_le_mul_of_nonneg_right hfour₀ (sq_nonneg (x i - z))
    have h₁ := mul_le_mul_of_nonneg_right height (sq_nonneg (x (i + 1) - z))
    rw [hdist] at h₁ ⊢
    unfold target
    nlinarith only [h₀, h₁, mul_nonneg (le_of_lt (w_pos (m + 1)))
      (sq_nonneg (3 * (x i - z) + 2))]

#print axioms permuted_facts
#print axioms pair_bound

end DyadicMeans
