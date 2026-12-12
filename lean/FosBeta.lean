import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First two tail integrals of a binomial rank polynomial. -/

namespace Fos
open Finset MeasureTheory

noncomputable def rankPoly (n k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range k, (n.choose j : ℝ) * t^j * (1-t)^(n-j)

private noncomputable def betaMonomial (a b : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, x^a * (1-x)^b

private theorem beta_zero (a : ℕ) : betaMonomial a 0 = 1 / ((a:ℝ)+1) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^(a+1)) (((a:ℝ)+1)*x^a) x := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hasDerivAt_pow (a+1) x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (f' := fun x => ((a:ℝ)+1)*x^a)
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at h
  apply (eq_div_iff (by positivity)).mpr
  simpa [betaMonomial, mul_comm] using h

/-- Integrate the derivative of a polynomial vanishing at both endpoints. -/
private theorem beta_step (a b : ℕ) :
    ((a:ℝ)+1) * betaMonomial a (b+1) = ((b:ℝ)+1) * betaMonomial (a+1) b := by
  let u := fun x : ℝ => ((a:ℝ)+1) * (x^a * (1-x)^(b+1))
  let v := fun x : ℝ => ((b:ℝ)+1) * (x^(a+1) * (1-x)^b)
  have hu : IntervalIntegrable u volume 0 1 := Continuous.intervalIntegrable (by unfold u; fun_prop) _ _
  have hv : IntervalIntegrable v volume 0 1 := Continuous.intervalIntegrable (by unfold v; fun_prop) _ _
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^(a+1) * (1-t)^(b+1)) (u x - v x) x := by
    have hg := ((hasDerivAt_id' x).const_sub (1:ℝ)).pow (b+1)
    have hprod := (hasDerivAt_pow (a+1) x).mul hg
    rw [show u x - v x =
      ((a+1:ℕ):ℝ)*x^(a+1-1)*(1-x)^(b+1) +
      x^(a+1)*(((b+1:ℕ):ℝ)*(1-x)^(b+1-1)*(-1)) by
      unfold u v
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      ring]
    exact hprod
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => u x - v x) (fun x _ => hd x) (hu.sub hv)
  rw [intervalIntegral.integral_sub hu hv] at h
  unfold u v at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  exact sub_eq_zero.mp (by simpa [betaMonomial] using h)

private theorem weighted_beta (a b : ℕ) :
    ((a+b).choose a : ℝ) * betaMonomial a b = 1 / (((a+b:ℕ):ℝ)+1) := by
  induction b generalizing a with
  | zero => simp [beta_zero]
  | succ b ih =>
    have hi := ih (a+1)
    rw [show a+1+b = a+(b+1) by omega] at hi
    have hc := Nat.choose_succ_right_eq (a+(b+1)) a
    rw [Nat.add_sub_cancel_left] at hc
    have hc' : ((a+(b+1)).choose (a+1) : ℝ) * ((a:ℝ)+1) =
        ((a+(b+1)).choose a : ℝ) * ((b:ℝ)+1) := by exact_mod_cast hc
    rw [← hi]
    apply mul_left_cancel₀ (show (a:ℝ)+1 ≠ 0 by positivity)
    calc
      _ = ((a+(b+1)).choose a : ℝ) * (((a:ℝ)+1) * betaMonomial a (b+1)) := by ring
      _ = ((a+(b+1)).choose a : ℝ) * ((b:ℝ)+1) * betaMonomial (a+1) b := by
        rw [beta_step, mul_assoc]
      _ = _ := by rw [← hc']; ring

private theorem mass (n j : ℕ) (hj : j ≤ n) :
    (n.choose j : ℝ) * betaMonomial j (n-j) = 1 / ((n:ℝ)+1) := by
  have h := weighted_beta j (n-j)
  rw [Nat.add_sub_of_le hj] at h
  exact h

private theorem moment (n j : ℕ) (hj : j ≤ n) :
    (∫ t in (0:ℝ)..1, 2*t * ((n.choose j : ℝ) * t^j * (1-t)^(n-j))) =
      2*((j:ℝ)+1) / (((n:ℝ)+1)*(n+2)) := by
  have he (t : ℝ) : 2*t * ((n.choose j : ℝ) * t^j * (1-t)^(n-j)) =
      (2*(n.choose j : ℝ)) * (t^(j+1) * (1-t)^(n-j)) := by rw [pow_succ]; ring
  have hc : ((n:ℝ)+1) * (n.choose j : ℝ) =
      ((n+1).choose (j+1) : ℝ) * ((j:ℝ)+1) := by exact_mod_cast Nat.add_one_mul_choose_eq n j
  have hm := mass (n+1) (j+1) (by omega)
  rw [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one] at hm
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  calc
    _ = 2 * (((n:ℝ)+1) * (n.choose j : ℝ)) * betaMonomial (j+1) (n-j) := by
      unfold betaMonomial
      ring
    _ = 2 * ((j:ℝ)+1) * (((n+1).choose (j+1) : ℝ) * betaMonomial (j+1) (n-j)) := by
      rw [hc]
      ring
    _ = _ := by rw [hm]; field_simp; ring

private theorem sum_twice (k : ℕ) :
    (∑ j ∈ range k, 2*((j:ℝ)+1)) = (k:ℝ)*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem rankPoly_mean (n k : ℕ) (hk : k ≤ n) :
    (∫ t in (0:ℝ)..1, rankPoly n k t) = (k:ℝ)/(n+1) := by
  unfold rankPoly
  rw [intervalIntegral.integral_finsetSum]
  · calc
      _ = ∑ _j ∈ range k, 1 / ((n:ℝ)+1) := by
        apply sum_congr rfl
        intro j hj
        simp_rw [mul_assoc (n.choose j : ℝ)]
        rw [intervalIntegral.integral_const_mul]
        exact mass n j ((mem_range.mp hj).le.trans hk)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem rankPoly_second (n k : ℕ) (hk : k ≤ n) :
    (∫ t in (0:ℝ)..1, 2*t*rankPoly n k t) = (k:ℝ)*(k+1)/((n+1)*(n+2)) := by
  unfold rankPoly
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      _ = ∑ j ∈ range k, 2*((j:ℝ)+1) / (((n:ℝ)+1)*(n+2)) :=
        sum_congr rfl fun j hj => moment n j ((mem_range.mp hj).le.trans hk)
      _ = _ := by rw [← Finset.sum_div, sum_twice]
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

end Fos

#print axioms Fos.rankPoly_mean
#print axioms Fos.rankPoly_second
