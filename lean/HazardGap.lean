import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

namespace HazardGap

/-- Keeping the energy increment fixed lets the difference in averages
absorb any fixed offset and both error margins. -/
theorem exists_gap {b c ε : ℝ} (_hb : 0 ≤ b) (hbc : b < c) (C : ℝ) (hε : 0 < ε) :
    ∃ X Y : ℝ, 0 < Y ∧ Y < X ∧ Y + ε < X ∧ C + b * X + ε < c * Y := by
  obtain ⟨Y, hY⟩ := exists_gt (max 0 ((C + b * (ε + ε) + ε) / (c - b)))
  obtain ⟨hpos, hratio⟩ := max_lt_iff.mp hY
  have hscaled := (div_lt_iff₀' (sub_pos.mpr hbc)).mp hratio
  rw [sub_mul] at hscaled
  refine ⟨Y + (ε + ε), Y, hpos, by linarith only [hε], by linarith only [hε], ?_⟩
  rw [mul_add]
  linarith only [hscaled]

/-- The same energies work for every pair of bounded travel errors. -/
theorem robust_reversal {b c ε : ℝ} (hb : 0 ≤ b) (hbc : b < c) (C : ℝ) (hε : 0 < ε) :
    ∃ X Y : ℝ, 0 < Y ∧ Y < X ∧ Y + ε < X ∧ C + b * X + ε < c * Y ∧
      ∀ δE δW : ℝ, |δE| ≤ ε → |δW| ≤ ε →
        0 < X - Y + δE ∧ C + b * X - c * Y + δW < 0 := by
  obtain ⟨X, Y, hY, hXY, hE, hW⟩ := exists_gap hb hbc C hε
  refine ⟨X, Y, hY, hXY, hE, hW, ?_⟩
  intro δE δW hdE hdW
  constructor
  · linarith only [hE, (abs_le.mp hdE).1]
  · linarith only [hW, (abs_le.mp hdW).2]

/-- It suffices to realize one order-preserving pair of errors for each
choice of energies. The errors may depend on both energies. -/
theorem separation_of_no_reversal {b c C ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε)
    (h : ∀ X Y : ℝ, 0 < Y → Y < X →
      ∃ δE δW : ℝ, |δE| ≤ ε ∧ |δW| ≤ ε ∧
        (0 < X - Y + δE → 0 ≤ C + b * X - c * Y + δW)) :
    c ≤ b := by
  apply le_of_not_gt
  intro hbc
  obtain ⟨X, Y, hY, hXY, _, _, hrev⟩ := robust_reversal hb hbc C hε
  obtain ⟨δE, δW, hdE, hdW, horder⟩ := h X Y hY hXY
  obtain ⟨hpos, hneg⟩ := hrev δE δW hdE hdW
  exact (not_lt_of_ge (horder hpos)) hneg

end HazardGap
