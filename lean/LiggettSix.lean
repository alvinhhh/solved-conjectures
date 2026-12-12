import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Log-concavity does not force nonnegative cubic factors

A degree-six counterexample to the explicit square-root-of-two condition
in Conjecture 6 of T. M. Liggett (2021), §4.
-/

open Polynomial

namespace LiggettSix

noncomputable def bad : ℝ[X] := C 100 * X ^ 2 - X + C 100
noncomputable def good₁ : ℝ[X] := C 50 * X ^ 2 + C 39 * X + C 60
noncomputable def good₂ : ℝ[X] := C 50 * X ^ 2 + C 106 * X + C 65
noncomputable def witness : ℝ[X] := bad * good₁ * good₂

def Nonnegative (p : ℝ[X]) : Prop := ∀ i : ℕ, 0 ≤ p.coeff i
def P3 (p : ℝ[X]) : Prop :=
  ∃ factors : List ℝ[X], factors.prod = p ∧
    ∀ q ∈ factors, q.natDegree ≤ 3 ∧ Nonnegative q

theorem bad_degree : bad.natDegree = 2 := by
  unfold bad
  compute_degree!

theorem bad_positive (x : ℝ) : 0 < bad.eval x := by
  simp only [bad, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  nlinarith [sq_nonneg (200 * x - 1)]

theorem good₁_positive (x : ℝ) : 0 < good₁.eval x := by
  simp only [good₁, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  nlinarith [sq_nonneg (100 * x + 39)]

theorem good₂_positive (x : ℝ) : 0 < good₂.eval x := by
  simp only [good₂, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  nlinarith [sq_nonneg (100 * x + 106)]

theorem witness_positive (x : ℝ) : 0 < witness.eval x := by
  simpa only [witness, eval_mul] using
    mul_pos (mul_pos (bad_positive x) (good₁_positive x)) (good₂_positive x)

theorem bad_irreducible : Irreducible bad := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [bad_degree]
  · intro x hx
    exact (ne_of_gt (bad_positive x)) hx

theorem bad_dvd_prod (l : List ℝ[X]) (h : bad ∣ l.prod) :
    ∃ q ∈ l, bad ∣ q := by
  induction l with
  | nil => exact False.elim (bad_irreducible.not_dvd_one h)
  | cons q qs ih =>
      simp only [List.prod_cons] at h
      rcases bad_irreducible.prime.dvd_or_dvd h with hq | hqs
      · exact ⟨q, List.mem_cons_self, hq⟩
      · obtain ⟨r, hr, hd⟩ := ih hqs
        exact ⟨r, List.mem_cons_of_mem q hr, hd⟩

theorem witness_not_P3 : ¬ P3 witness := by
  rintro ⟨l, hl, hp⟩
  have hdiv : bad ∣ l.prod := by
    rw [hl]
    exact ⟨good₁ * good₂, by simp [witness, mul_assoc]⟩
  obtain ⟨q, hq, hbad⟩ := bad_dvd_prod l hdiv
  obtain ⟨hdeg, hnonneg⟩ := hp q hq
  have hqdiv : q ∣ witness := by simpa only [hl] using List.dvd_prod hq
  have hqroot : ∀ x : ℝ, q.eval x ≠ 0 := by
    intro x hx
    obtain ⟨s, hs⟩ := hqdiv
    have hz : witness.eval x = 0 := by rw [hs, eval_mul, hx, zero_mul]
    exact (ne_of_gt (witness_positive x)) hz
  have hq0 : q ≠ 0 := by
    intro hz
    exact hqroot 0 (by simp [hz])
  obtain ⟨r, hr⟩ := hbad
  have hr0 : r ≠ 0 := by
    intro hz
    exact hq0 (by simp [hr, hz])
  have hdegR : r.natDegree ≤ 1 := by
    have hd : q.natDegree = 2 + r.natDegree := by
      rw [hr, natDegree_mul bad_irreducible.ne_zero hr0, bad_degree]
    omega
  have hdegR0 : r.natDegree = 0 := by
    by_contra hn
    have hd : r.natDegree = 1 := by omega
    have hdr : r.degree = 1 := by
      rw [degree_eq_natDegree hr0, hd]
      norm_num
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hdr
    apply hqroot x
    rw [hr, eval_mul, hx, mul_zero]
  have hrC : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero hdegR0
  have h₁ := hnonneg 1
  have h₂ := hnonneg 2
  rw [hr, hrC, mul_comm, coeff_C_mul] at h₁ h₂
  norm_num [bad, coeff_X] at h₁ h₂
  have hz : r.coeff 0 = 0 := by linarith
  exact hr0 (hrC.trans (by rw [hz, map_zero]))

theorem witness_expansion : witness =
    C 390000 + C 885600 * X + C 1419505 * X ^ 2 + C 1604116 * X ^ 3 +
    C 1281150 * X ^ 4 + C 722500 * X ^ 5 + C 250000 * X ^ 6 := by
  unfold witness bad good₁ good₂
  simp only [C_ofNat]
  ring

theorem witness_degree : witness.natDegree = 6 := by
  rw [witness_expansion]
  compute_degree!

theorem witness_coeff_positive (i : ℕ) (hi : i ≤ 6) : 0 < witness.coeff i := by
  interval_cases i <;> norm_num [witness_expansion]

theorem witness_log_concavity (i : ℕ) (hi : 1 ≤ i) (hi' : i < 6) :
    Real.sqrt 2 * witness.coeff (i-1) * witness.coeff (i+1) <
      witness.coeff i ^ 2 := by
  have hs : Real.sqrt 2 < (99 / 70 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  interval_cases i <;> norm_num [witness_expansion] <;> nlinarith

/-- A counterexample to the universal sufficient condition, with strict inequalities. -/
theorem counterexample :
    ∃ p : ℝ[X], p.natDegree = 6 ∧
      (∀ i, i ≤ p.natDegree → 0 < p.coeff i) ∧
      (∀ i, 1 ≤ i → i < p.natDegree →
        Real.sqrt 2 * p.coeff (i - 1) * p.coeff (i + 1) ≤ p.coeff i ^ 2) ∧ ¬ P3 p := by
  refine ⟨witness, witness_degree, ?_, ?_, witness_not_P3⟩
  · rw [witness_degree]
    exact witness_coeff_positive
  · rw [witness_degree]
    exact fun i h h' => (witness_log_concavity i h h').le

#print axioms counterexample
#print axioms witness_not_P3
#print axioms witness_log_concavity

end LiggettSix
