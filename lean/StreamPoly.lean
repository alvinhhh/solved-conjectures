import StreamRate
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Real polynomials attached to columns, including the common shift
forced by comparing two copies of the same block. -/
noncomputable section
namespace BinomialRows.Stream
open Polynomial Finset
variable {d n P : ℕ}

def curve (n : ℕ) (c : Column d P) : ℝ[X] :=
  C (P : ℝ)⁻¹ * (C (P : ℝ) * X +
    ∑ h : Fin (d+1), C (Stream.coeff n c h : ℝ) * X^h.val)

theorem curve_eval (n : ℕ) (c : Column d P) (i : ℕ) : (curve n c).eval (i:ℝ) = rate n c i := by
  simp only [curve,rate,raw,eval_mul,eval_C,eval_add,eval_X,eval_finsetSum,eval_pow,
    div_eq_inv_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

theorem curve_degree (n : ℕ) (hd : 1 ≤ d) (c : Column d P) : (curve n c).natDegree ≤ d := by
  unfold curve
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; exact hd)
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

private theorem one_term (n : ℕ) (c : Column d P) (i : Fin (d+1)) :
    (∑ h : Fin (d+1), C (Stream.coeff n c h : ℝ) * X^h.val).coeff i.val =
      (Stream.coeff n c i : ℝ) := by
  rw [finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (show i.val ≠ j.val from mt Fin.ext hj.symm)]
  · simp

theorem curve_coeff (n : ℕ) (c e : Column d P) (i : Fin (d+1)) :
    (curve n c - curve n e).coeff i.val =
      ((Stream.coeff n c i : ℝ) - Stream.coeff n e i) / P := by
  rw [coeff_sub,curve,curve,coeff_C_mul,coeff_C_mul,coeff_add,coeff_add,
    one_term,one_term,div_eq_inv_mul]
  ring

theorem curve_lower (n : ℕ) (hd : 1 ≤ d) (c e : Column d P) (i : Fin (d+1))
    (h : ∀ j, i < j → c j = e j) :
    (curve n c - curve n e).natDegree ≤ i.val := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro a ha
  by_cases he : a ≤ d
  · let j : Fin (d+1) := ⟨a,by omega⟩
    change (curve n c - curve n e).coeff j.val = 0
    rw [curve_coeff]
    simp [Stream.coeff,h j ha]
  · apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    exact lt_of_le_of_lt (max_le (curve_degree n hd c) (curve_degree n hd e)) (by omega)

def comparison (n : ℕ) (c e : Column d P) (s t : ℤ) : ℝ[X] :=
  curve n c - (curve n e).comp (X + C (s : ℝ)) + C (t : ℝ)

theorem comparison_degree (n : ℕ) (hd : 1 ≤ d) (c e : Column d P) (s t : ℤ) :
    (comparison n c e s t).natDegree ≤ d := by
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_sub_le _ _).trans
    apply max_le (curve_degree n hd c)
    apply natDegree_comp_le.trans
    rw [natDegree_X_add_C,mul_one]
    exact curve_degree n hd e
  · simp

theorem comparison_eval (n : ℕ) (c e : Column d P) (s t : ℤ) (x : ℝ) :
    (comparison n c e s t).eval x =
      (curve n c).eval x - (curve n e).eval (x+s) + t := by
  rw [comparison,eval_add,eval_C,eval_sub,eval_comp,eval_add,eval_X,eval_C]

theorem comparison_at (n : ℕ) (c e : Column d P) {s t : ℤ} {i j : ℕ}
    (hs : (j : ℤ) = i + s)
    (ht : (rankAt n e j : ℤ) = rankAt n c i + t) :
    (comparison n c e s t).eval (i:ℝ) = errorAt n c i - errorAt n e j := by
  have hs' : (j : ℝ) = i + (s : ℝ) := by exact_mod_cast hs
  have ht' : (rankAt n e j : ℝ) = rankAt n c i + (t : ℝ) := by exact_mod_cast ht
  rw [comparison_eval,← hs',curve_eval,curve_eval,errorAt,errorAt,ht']
  ring

end BinomialRows.Stream

#print axioms BinomialRows.Stream.curve
#print axioms BinomialRows.Stream.curve_eval
#print axioms BinomialRows.Stream.curve_degree
#print axioms BinomialRows.Stream.curve_coeff
#print axioms BinomialRows.Stream.curve_lower
#print axioms BinomialRows.Stream.comparison
#print axioms BinomialRows.Stream.comparison_degree
#print axioms BinomialRows.Stream.comparison_eval
#print axioms BinomialRows.Stream.comparison_at
