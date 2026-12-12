import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed polynomial area from evaluation of a primitive. -/

namespace SSI
open Polynomial

private theorem primitive_exists (P : ℝ[X]) : ∃ Q : ℝ[X], derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨F, rfl⟩ := hp
    obtain ⟨G, rfl⟩ := hq
    exact ⟨F + G, map_add derivative F G⟩
  | monomial n c =>
    refine ⟨monomial (n+1) (c / (n+1 : ℝ)), ?_⟩
    rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity : (n+1 : ℝ) ≠ 0)]

private noncomputable def primitive (P : ℝ[X]) : ℝ[X] :=
  Classical.choose (primitive_exists P)

private noncomputable def delta (l r : ℝ) (P : ℝ[X]) : ℝ :=
  (primitive P).eval r - (primitive P).eval l

private theorem delta_deriv (l r : ℝ) (P : ℝ[X]) :
    delta l r (derivative P) = P.eval r - P.eval l := by
  have hd : derivative (primitive (derivative P) - P) = 0 := by
    rw [map_sub, show derivative (primitive (derivative P)) = derivative P from
      Classical.choose_spec (primitive_exists (derivative P)), sub_self]
  let Q := primitive (derivative P)
  have he : (Q - P).eval r = (Q - P).eval l := by
    change derivative (Q - P) = 0 at hd
    rw [eq_C_of_derivative_eq_zero hd, eval_C, eval_C]
  rw [eval_sub, eval_sub] at he
  change Q.eval r - Q.eval l = P.eval r - P.eval l
  calc
    _ = (Q.eval r - P.eval r) + P.eval r - Q.eval l := by ring
    _ = _ := by rw [he]; ring

/-- The linear functional taking a polynomial to its signed area from l to r. -/
noncomputable def area (l r : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun := delta l r
  map_add' := by
    intro P Q
    obtain ⟨F, rfl⟩ := primitive_exists P
    obtain ⟨G, rfl⟩ := primitive_exists Q
    rw [← map_add, delta_deriv, delta_deriv, delta_deriv, eval_add, eval_add]
    ring
  map_smul' := by
    intro c P
    obtain ⟨F, rfl⟩ := primitive_exists P
    change delta l r (c • derivative F) = c • delta l r (derivative F)
    rw [← map_smul, delta_deriv, delta_deriv, eval_smul, eval_smul, smul_sub]

theorem area_deriv (l r : ℝ) (P : ℝ[X]) :
    area l r (derivative P) = P.eval r - P.eval l :=
  delta_deriv l r P

theorem area_split (l m r : ℝ) (P : ℝ[X]) :
    area l m P + area m r P = area l r P := by
  obtain ⟨Q, rfl⟩ := primitive_exists P
  rw [area_deriv, area_deriv, area_deriv]
  ring

theorem area_nonneg {l r : ℝ} (hlr : l ≤ r) (P : ℝ[X])
    (hp : ∀ x ∈ Set.Icc l r, 0 ≤ P.eval x) :
    0 ≤ area l r P := by
  obtain ⟨Q, rfl⟩ := primitive_exists P
  rw [area_deriv, sub_nonneg]
  have hm : MonotoneOn (fun x => Q.eval x) (Set.Icc l r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
      (f' := fun x => (derivative Q).eval x)
      (fun x _ => (Q.hasDerivAt x).continuousAt.continuousWithinAt)
      (fun x _ => (Q.hasDerivAt x).hasDerivWithinAt)
      (fun x hx => hp x (interior_subset hx))
  exact hm (Set.left_mem_Icc.mpr hlr) (Set.right_mem_Icc.mpr hlr) hlr

private theorem beta_step (a b : ℕ) :
    (a+1 : ℝ) * area 0 1 (X^a * (1-X)^(b+1)) =
      (b+1 : ℝ) * area 0 1 (X^(a+1) * (1-X)^b) := by
  have hd : derivative (X^(a+1) * (1-X)^(b+1) : ℝ[X]) =
      (a+1 : ℝ) • (X^a * (1-X)^(b+1) : ℝ[X]) -
      (b+1 : ℝ) • (X^(a+1) * (1-X)^b : ℝ[X]) := by
    rw [derivative_mul, derivative_X_pow_succ, derivative_pow_succ, map_sub,
      derivative_one, derivative_X, smul_eq_C_mul, smul_eq_C_mul]
    ring
  have h := area_deriv 0 1 (X^(a+1) * (1-X)^(b+1))
  rw [hd, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  apply sub_eq_zero.mp
  rw [h]
  simp

theorem area_beta (a b : ℕ) :
    area 0 1 (X^a * (1-X)^b) =
      (a.factorial : ℝ) * b.factorial / (a+b+1).factorial := by
  induction b generalizing a with
  | zero =>
    have h := area_deriv 0 1 (X^(a+1))
    rw [derivative_X_pow_succ, ← smul_eq_C_mul, map_smul, smul_eq_mul] at h
    have hv : (a+1 : ℝ) * area 0 1 (X^a) = 1 := by simpa using h
    rw [pow_zero, mul_one, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hf : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    apply (eq_div_iff (mul_ne_zero (by positivity) hf)).mpr
    rw [← mul_assoc, mul_comm _ (a+1 : ℝ), hv, one_mul]
  | succ b ih =>
    apply mul_left_cancel₀ (by positivity : (a+1 : ℝ) ≠ 0)
    rw [beta_step, ih, show a + 1 + b = a + b.succ by omega,
      Nat.factorial_succ a, Nat.factorial_succ b, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_add, Nat.cast_add, Nat.cast_one]
    ring


end SSI

#print axioms SSI.area_deriv
#print axioms SSI.area_split
#print axioms SSI.area_nonneg
#print axioms SSI.area_beta
#print axioms SSI.area
