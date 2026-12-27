import KMRule
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# The initial interval for the floor search

The primitive of fractional part is used only by its explicit formula.
The proof bounds any interval, including a wrap across an integer.
-/

namespace IntegerRounding

open Finset

noncomputable def prim (x : ℝ) : ℝ := ((⌊x⌋ : ℝ) + (x - ⌊x⌋)^2) / 2

noncomputable def rad : ℝ := Real.sqrt 2 - 1

theorem rad_spec : 0 < rad ∧ rad < 1/2 ∧ rad^2 + 2*rad = 1 := by
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg 2
  unfold rad
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

theorem arc_bound (y x : ℝ) :
    2*(prim (y+x)-prim y) ≤ x + (x-⌊x⌋)*(1-(x-⌊x⌋)) := by
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have hy := Int.floor_le y
  have hy' := Int.lt_floor_add_one y
  have hz := Int.floor_le (y+x)
  have hz' := Int.lt_floor_add_one (y+x)
  have hl : ⌊y⌋+⌊x⌋ ≤ ⌊y+x⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have hu : ⌊y+x⌋ < ⌊y⌋+⌊x⌋+2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith
  have cases : ⌊y+x⌋ = ⌊y⌋+⌊x⌋ ∨ ⌊y+x⌋ = ⌊y⌋+⌊x⌋+1 := by omega
  unfold prim
  rcases cases with e|e
  · rw [e] at hz' ⊢
    push_cast at hz' ⊢
    have hp := mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 1 - (y - ⌊y⌋) - (x - ⌊x⌋) by linarith)
    linarith
  · rw [e] at hz ⊢
    push_cast at hz ⊢
    have hp := mul_nonneg (show 0 ≤ 1 - (x - ⌊x⌋) by linarith)
      (show 0 ≤ (y - ⌊y⌋) + (x - ⌊x⌋) - 1 by linarith)
    linarith

theorem mean_bound (y x : ℝ) (h : 2*rad ≤ x) :
    prim (y+x) - prim y ≤ (1-rad)*x := by
  obtain ⟨hd, he, de⟩ := rad_spec
  have hx : 0 ≤ x := by linarith
  have h0 := Int.floor_nonneg.mpr hx
  have bound := arc_bound y x
  by_cases hm : ⌊x⌋ = 0
  · rw [hm, Int.cast_zero] at bound
    linarith [mul_le_mul_of_nonneg_right h hx]
  · have hi : 1 ≤ (⌊x⌋ : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ ⌊x⌋ by omega)
    have hmul := mul_nonneg (show 0 ≤ 1 - 2*rad by linarith) (sub_nonneg.mpr hi)
    have hsq := sq_nonneg (x - ⌊x⌋ - rad)
    linarith

variable {I : Type*} [Fintype I]

noncomputable def potential (w : I → ℝ) (t : ℝ) : ℝ :=
  t^2/2 - ∑ i, prim (t*w i) / w i

theorem initial (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (a b : ℝ) (left : a = (1-rad)*Fintype.card I - rad)
    (right : b = (1-rad)*Fintype.card I + rad) :
    potential w a ≤ potential w b := by
  have hwidth : b-a = 2*rad := by linarith
  have term (i : I) :
      prim (b*w i) / w i - prim (a*w i) / w i ≤ (1-rad)*(b-a) := by
    rw [← sub_div, div_le_iff₀ (by linarith [hw i] : 0 < w i)]
    have hl : 2*rad ≤ (b-a)*w i := by
      rw [hwidth]
      nlinarith [hw i, rad_spec.1]
    have hb := mean_bound (a*w i) ((b-a)*w i) hl
    rw [show a*w i + (b-a)*w i = b*w i by ring, ← mul_assoc] at hb
    exact hb
  have hs := sum_le_sum (s := univ) (fun i _ => term i)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  have hid : (Fintype.card I : ℝ) * ((1-rad)*(b-a)) = b^2/2-a^2/2 := by
    rw [left, right]
    ring
  unfold potential
  linarith

end IntegerRounding

#print axioms IntegerRounding.rad_spec
#print axioms IntegerRounding.arc_bound
#print axioms IntegerRounding.mean_bound
#print axioms IntegerRounding.initial
