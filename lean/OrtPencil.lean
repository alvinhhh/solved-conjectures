import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial obstruction for a pair of row permutations

For a transitive pair, grounding a single diagonal entry removes the
constant kernel. Every nontrivial modular pattern is then a zero of
an integer polynomial whose only possible real zeros are zero and one.
-/

open Matrix Polynomial
open scoped BigOperators

namespace RowTrade

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Connected (P Q : Equiv.Perm ι) : Prop :=
  ∀ U : ι → Prop, (∀ i, U i → U (P i)) → (∀ i, U i → U (Q i)) →
    ∀ a b, U a → U b

def pencil {R : Type*} [CommRing R] (P Q : Equiv.Perm ι) (b : ι) (t : R) :
    Matrix ι ι R := Matrix.of fun i j =>
  (if i = j then t else 0) - (if P i = j then 1 else 0) -
    (if Q i = j then t - 1 else 0) + (if b = j then (if i = b then 1 else 0) else 0)

noncomputable def pattern (P Q : Equiv.Perm ι) (b : ι) : ℤ[X] :=
  (pencil P Q b (X : ℤ[X])).det

variable {R : Type*} [CommRing R]

theorem eval_pattern (P Q : Equiv.Perm ι) (b : ι) (t : R) :
    eval₂ (Int.castRingHom R) t (pattern P Q b) = (pencil P Q b t).det := by
  change (eval₂RingHom (Int.castRingHom R) t) _ = _
  unfold pattern
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [pencil, RingHom.mapMatrix_apply, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem apply_pencil (P Q : Equiv.Perm ι) (b : ι) (t : R) (v : ι → R) (i : ι) :
    (pencil P Q b t *ᵥ v) i =
      t * v i - v (P i) - (t - 1) * v (Q i) + (if i = b then v b else 0) := by
  simp [pencil, Matrix.mulVec, dotProduct, sub_mul, add_mul, ite_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem row_zero [IsDomain R] (P Q : Equiv.Perm ι) (b : ι) (t : R) (v : ι → R)
    (hne : ∃ i, v i ≠ v b) (h : ∀ i, t * v i - v (P i) = (t - 1) * v (Q i)) :
    eval₂ (Int.castRingHom R) t (pattern P Q b) = 0 := by
  rw [eval_pattern, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun i => v i - v b, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hne
    exact fun he => hi (sub_eq_zero.mp (congrFun he i))
  · ext i
    rw [apply_pencil]
    simp only [sub_self, ite_self, Pi.zero_apply]
    linear_combination h i

omit [DecidableEq ι] in
private theorem constant_real (P Q : Equiv.Perm ι) (hc : Connected P Q)
    (t : ℝ) (ht : t ≠ 0) (ho : t ≠ 1) (v : ι → ℝ)
    (h : ∀ i, t * v i - v (P i) = (t - 1) * v (Q i)) (a b : ι) : v a = v b := by
  have eq (i : ι) : t * (t-1) * (v i - v (Q i))^2 =
      v (P i)^2 - t * v i^2 + (t - 1) * v (Q i)^2 := by
    have e : v (P i) = t * v i - (t - 1) * v (Q i) := by linarith [h i]
    rw [e]
    ring
  have sum0 : t * (t-1) * ∑ i, (v i - v (Q i))^2 = 0 := by
    rw [Finset.mul_sum]
    simp_rw [eq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Equiv.sum_comp P (fun i => v i ^ 2), Equiv.sum_comp Q (fun i => v i ^ 2)]
    ring
  have hv := (mul_eq_zero.mp sum0).resolve_left (mul_ne_zero ht (sub_ne_zero.mpr ho))
  have hq (i : ι) : v i = v (Q i) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (v i - v (Q i)))).mp hv i (Finset.mem_univ _)))
  have hp (i : ι) : v i = v (P i) := by
    have hi := h i
    rw [← hq i] at hi
    linarith
  exact hc (fun i => v a = v i) (fun i hi => hi.trans (hp i))
    (fun i hi => hi.trans (hq i)) a b rfl

theorem real_roots (P Q : Equiv.Perm ι) (hc : Connected P Q) (b : ι) (t : ℝ)
    (ht : t ≠ 0) (ho : t ≠ 1) :
    eval₂ (Int.castRingHom ℝ) t (pattern P Q b) ≠ 0 := by
  rw [eval_pattern, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,he⟩
  have H (i : ι) := congrFun he i
  simp only [apply_pencil, Pi.zero_apply] at H
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) (fun i _ => H i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp P v, Equiv.sum_comp Q v] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero] at hs
  have hb : v b = 0 := by linarith
  simp only [hb, ite_self, add_zero] at H
  apply hv
  funext i
  exact (constant_real P Q hc t ht ho v (fun j => sub_eq_zero.mp (H j)) i b).trans hb

end RowTrade

#print axioms RowTrade.eval_pattern
#print axioms RowTrade.apply_pencil
#print axioms RowTrade.row_zero
#print axioms RowTrade.real_roots
