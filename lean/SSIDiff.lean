import SSIDefs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith

noncomputable section
namespace SSI
open Finset

variable {α : Type} [DecidableEq α]

theorem D_apply (A : Finset α) (f : Game α) (S : Finset α) :
    D A f S = ∑ i ∈ A, diff i f S := Finset.sum_apply _ _ _

theorem diff_comm (i j : α) (f : Game α) (S : Finset α) :
    diff i (diff j f) S = diff j (diff i f) S := by
  by_cases h : i = j
  · rw [h]
  have he : (S.erase i).erase j = (S.erase j).erase i := by
    ext k
    simp only [mem_erase]
    exact and_left_comm
  simp only [diff, erase_insert_of_ne h, erase_insert_of_ne (Ne.symm h), he,
    insert_comm i j]
  ring

theorem commute (A T : Finset α) (f : Game α) : D A (D T f) = D T (D A f) := by
  have h (B : Finset α) (i : α) (S : Finset α) :
      diff i (D B f) S = ∑ j ∈ B, diff i (diff j f) S := by
    simp only [diff, D_apply, sum_sub_distrib]
  funext S
  simp only [D_apply, h]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => diff_comm i j f S

theorem D_sub (A : Finset α) (f g : Game α) : D A (f - g) = D A f - D A g := by
  funext S
  simp only [Pi.sub_apply, D_apply, diff, sum_sub_distrib]
  ring

theorem D_smul (A : Finset α) (c : ℝ) (f : Game α) : D A (c • f) = c • D A f := by
  funext S
  simp only [Pi.smul_apply, smul_eq_mul, D_apply, diff, mul_sub, mul_sum]

theorem residual (w : α → ℝ) (q : ℝ) (v : Game α) (A T : Finset α) :
    D A (R w q v T) - D T (R w q v A) =
    W w T • D A v - W w A • D T v := by
  rw [R, R, D_sub, D_sub, D_smul, D_smul, commute A T (H w q)]
  funext S
  simp only [Pi.sub_apply]
  ring

theorem weight_step (w : α → ℝ) (i : α) (S : Finset α) :
    W w (insert i S) = W w (S.erase i) + w i := by
  unfold W
  rw [← insert_erase_eq_insert (a := i) (s := S), sum_insert (notMem_erase i S), add_comm]

private theorem gate_bounds (s : Bool) (q x y z : ℝ) (hxy : x ≤ y) (hz : z = x ∨ z = y) :
    let g : ℝ → ℝ := fun u => if test s q u then 1 else 0
    0 ≤ g y - g x ∧
    |(y-x) * g z - (max (y-q) 0 - max (x-q) 0)| ≤ (y-x) * (g y - g x) := by
  dsimp only
  by_cases hx : test s q x
  · have hy : test s q y := by
      cases s <;> simp [test] at hx ⊢ <;> linarith
    have hq : q ≤ x := by cases s <;> simp [test] at hx <;> linarith
    have hw : test s q z := hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
    rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left hw, max_eq_left (sub_nonneg.mpr (hq.trans hxy)),
      max_eq_left (sub_nonneg.mpr hq)]
    simp only [mul_one, sub_self, mul_zero]
    exact ⟨le_rfl, abs_le.mpr (by constructor <;> linarith)⟩
  have hq : x ≤ q := by cases s <;> simp [test] at hx <;> linarith
  rw [ite_eq_right hx, max_eq_right (sub_nonpos.mpr hq)]
  by_cases hy : test s q y
  · have hq' : q ≤ y := by cases s <;> simp [test] at hy <;> linarith
    rw [ite_eq_left hy, max_eq_left (sub_nonneg.mpr hq')]
    simp only [sub_zero, mul_one]
    refine ⟨zero_le_one, abs_le.mpr ?_⟩
    split <;> simp only [mul_one, mul_zero] <;> constructor <;> linarith
  · have hq' : y ≤ q := by cases s <;> simp [test] at hy <;> linarith
    have hw : ¬ test s q z := hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
    rw [ite_eq_right hy, ite_eq_right hw, max_eq_right (sub_nonpos.mpr hq')]
    simp

theorem swing_bounds (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (s : Bool)
    (i : α) (S : Finset α) :
    0 ≤ diff i (V s w q) S ∧
    |w i * V s w q S - diff i (H w q) S| ≤ w i * diff i (V s w q) S := by
  have hz : W w S = W w (S.erase i) ∨ W w S = W w (insert i S) := by
    by_cases hi : i ∈ S
    · exact Or.inr (by rw [insert_eq_of_mem hi])
    · exact Or.inl (by rw [erase_eq_of_notMem hi])
  have hx := gate_bounds s q (W w (S.erase i)) (W w (insert i S)) (W w S)
    (by rw [weight_step]; exact le_add_of_nonneg_right (hw i)) hz
  dsimp only at hx
  rw [show W w (insert i S) - W w (S.erase i) = w i by rw [weight_step, add_sub_cancel_left]] at hx
  exact hx

theorem swing_nonneg (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (s : Bool)
    (A : Finset α) (S : Finset α) : 0 ≤ D A (V s w q) S := by
  rw [D_apply]
  exact sum_nonneg fun i _ => (swing_bounds w hw q s i S).1

theorem residual_le (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (s : Bool)
    (A : Finset α) (δ : ℝ) (hA : ∀ i ∈ A, w i ≤ δ) (S : Finset α) :
    |R w q (V s w q) A S| ≤ δ * D A (V s w q) S := by
  rw [R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, W, sum_mul, D_apply,
    ← sum_sub_distrib, D_apply, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨h₁, h₂⟩ := swing_bounds w hw q s i S
  exact h₂.trans (mul_le_mul_of_nonneg_right (hA i hi) h₁)

end SSI

#print axioms SSI.D_apply
#print axioms SSI.diff_comm
#print axioms SSI.commute
#print axioms SSI.D_sub
#print axioms SSI.D_smul
#print axioms SSI.residual
#print axioms SSI.weight_step
#print axioms SSI.swing_bounds
#print axioms SSI.swing_nonneg
#print axioms SSI.residual_le
