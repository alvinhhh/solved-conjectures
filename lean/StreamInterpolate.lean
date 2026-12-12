import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divided differences bound a coefficient and control extrapolation from
separated real nodes. In particular, this does not require an integer zero. -/
noncomputable section
namespace BinomialRows.Stream
open Polynomial

private theorem divide_step {k : ℕ} (Q : ℝ[X]) (x : ℝ)
    (hq : Q.natDegree ≤ k+1) :
    ∃ R : ℝ[X], R.natDegree ≤ k ∧ Q.coeff (k+1) = R.coeff k ∧
      ∀ y, Q.eval y = Q.eval x + R.eval y * (y-x) := by
  let R := Q /ₘ (X - C x)
  have hr : R.natDegree ≤ k := by
    unfold R
    rw [natDegree_divByMonic _ (monic_X_sub_C _),
      natDegree_X_sub_C]
    omega
  have eq : C (Q.eval x) + R * (X-C x) = Q := by
    rw [mul_comm,← modByMonic_X_sub_C_eq_C_eval]
    exact modByMonic_add_div _ _
  refine ⟨R,hr,?_,?_⟩
  · have hc := congrArg (fun p : ℝ[X] => p.coeff (k+1)) eq
    rw [coeff_add,coeff_mul_X_sub_C,coeff_eq_zero_of_natDegree_lt (show R.natDegree < k+1 by omega),
      coeff_eq_zero_of_natDegree_lt (show (C (Q.eval x)).natDegree < k+1 by simp)] at hc
    simpa using hc.symm
  · intro y
    have he := congrArg (fun p : ℝ[X] => p.eval y) eq
    simpa using he.symm

theorem interpolate {d : ℕ} {L ε M : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (Q : ℝ[X]) (hQ : Q.natDegree ≤ d) (x : Fin (d+1) → ℝ)
    (sep : ∀ i j, i < j → L ≤ x j - x i) (small : ∀ i, |Q.eval (x i)| ≤ ε)
    (y : ℝ) (dist : ∀ i, |y-x i| ≤ M) :
    |Q.coeff d| ≤ ε*(2/L)^d ∧ |Q.eval y| ≤ ε*(1+2*M/L)^d := by
  induction d generalizing ε Q with
  | zero =>
    have he : ∀ z, Q.eval z = Q.coeff 0 := by
      intro z
      exact (congrArg (fun p : ℝ[X] => p.eval z) (eq_C_of_natDegree_le_zero hQ)).trans eval_C
    have h := small 0
    rw [he] at h
    rw [he,pow_zero,pow_zero,mul_one]
    exact ⟨h,h⟩
  | succ k ih =>
    obtain ⟨R,hr,hc,he⟩ := divide_step Q (x 0) hQ
    let v (i : Fin (k+1)) := x i.succ
    have hs : ∀ i, |R.eval (v i)| ≤ ε*(2/L) := by
      intro i
      have hl := sep 0 i.succ (Fin.succ_pos _)
      have ht : |R.eval (v i)| * L ≤ ε + ε := by
        calc
          _ ≤ |R.eval (v i)| * |v i-x 0| := mul_le_mul_of_nonneg_left
            (hl.trans (le_abs_self _)) (abs_nonneg _)
          _ = |Q.eval (v i)-Q.eval (x 0)| := by
            rw [he (v i),add_sub_cancel_left,abs_mul]
          _ ≤ _ := (abs_sub _ _).trans (add_le_add (small i.succ) (small 0))
      rw [← mul_div_assoc,le_div_iff₀ hL,mul_two]
      exact ht
    obtain ⟨ic,iv⟩ := ih (by positivity : 0 ≤ ε*(2/L)) R hr v
      (fun i j h => sep _ _ (Fin.succ_lt_succ_iff.mpr h)) hs (fun i => dist i.succ)
    constructor
    · rw [hc,pow_succ]
      exact ic.trans_eq (by ring)
    · have hlow : 1 ≤ (1+2*M/L)^k := one_le_pow₀ (by linarith [show 0 ≤ 2*M/L by positivity])
      rw [he y,pow_succ]
      calc
        _ ≤ |Q.eval (x 0)| + |R.eval y * (y-x 0)| := abs_add_le _ _
        _ ≤ ε + (ε*(2/L)*(1+2*M/L)^k)*M := by
          rw [abs_mul]
          exact add_le_add (small 0) (mul_le_mul iv (dist 0) (abs_nonneg _) (by positivity))
        _ ≤ ε*(1+2*M/L)^k + (ε*(2/L)*(1+2*M/L)^k)*M :=
          add_le_add (by simpa using mul_le_mul_of_nonneg_left hlow hε) le_rfl
        _ = _ := by ring

end BinomialRows.Stream

#print axioms BinomialRows.Stream.interpolate
