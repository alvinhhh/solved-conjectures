import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace RootGame

theorem four (L : Fin 4 → ℝ) (r : ℝ) (h₀ : 4 / 25 ≤ r) (h₁ : r ≤ 81 / 100)
    (hA : 97 / 100 ≤ L 0) (hB : 247 / 250 + r ≤ L 1)
    (hC : 247 / 250 + (97 / 100 - r) ≤ L 2) (hD : 2 * (247 / 250) ≤ L 3) :
    ∃ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ t : Fin 4 → ℝ, (∀ i, 0 ≤ t i) → (∑ i, t i) ≤ 2 →
        (84 / 125 : ℝ) ≤ ∑ i, p i * L i * (1 - t i) := by
  have hb : 0 < (247 / 250 : ℝ) + r := by linarith
  have hc : 0 < (247 / 250 : ℝ) + (97 / 100 - r) := by linarith
  have hL : ∀ i, 0 < L i := by
    intro i
    fin_cases i <;> dsimp <;> linarith
  have hadd (a b : ℝ) (ha : a ≠ 0) (hb' : b ≠ 0) :
      1 / a + 1 / b = (a + b) / (a * b) := by
    field_simp
    ring
  have hmiddle :
      1 / ((247 / 250 : ℝ) + r) + 1 / (247 / 250 + (97 / 100 - r)) ≤
        143 / 100 := by
    have hinterval : 0 ≤ (r - 4 / 25) * (81 / 100 - r) :=
      mul_nonneg (by linarith) (by linarith)
    calc
      _ = ((247 / 250 + r) + (247 / 250 + (97 / 100 - r))) /
          ((247 / 250 + r) * (247 / 250 + (97 / 100 - r))) := by
        exact hadd _ _ (ne_of_gt hb) (ne_of_gt hc)
      _ ≤ 143 / 100 := by
        apply (div_le_iff₀ (mul_pos hb hc)).2
        nlinarith
  let Z : ℝ := ∑ i, 1 / L i
  have hZ : 0 < Z := by
    dsimp [Z]
    rw [Fin.sum_univ_four]
    exact add_pos (add_pos (add_pos (one_div_pos.mpr (hL 0))
      (one_div_pos.mpr (hL 1))) (one_div_pos.mpr (hL 2))) (one_div_pos.mpr (hL 3))
  have hZbound : Z ≤ 125 / 42 := by
    have ha := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 97 / 100) hA
    have hb' := one_div_le_one_div_of_le hb hB
    have hc' := one_div_le_one_div_of_le hc hC
    have hd := one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 2 * (247 / 250)) hD
    dsimp [Z]
    rw [Fin.sum_univ_four]
    norm_num at ha hd
    simp only [one_div] at ha hb' hc' hd hmiddle ⊢
    linarith
  refine ⟨fun i => (1 / L i) / Z, ?_, ?_, ?_⟩
  · intro i
    exact div_nonneg (le_of_lt (one_div_pos.mpr (hL i))) (le_of_lt hZ)
  · rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ)
  · intro t _ht hsum
    have hterm (i : Fin 4) : (1 / L i / Z) * L i * (1 - t i) = (1 - t i) / Z := by
      field_simp [ne_of_gt (hL i), ne_of_gt hZ]
    have hpayoff : (∑ i, (1 / L i / Z) * L i * (1 - t i)) =
        (4 - ∑ i, t i) / Z := by
      simp_rw [hterm]
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      norm_num
    rw [hpayoff]
    apply (le_div_iff₀ hZ).2
    nlinarith


end RootGame
