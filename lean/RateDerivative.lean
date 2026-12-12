import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace ParallelRates

open Filter
open scoped Topology

def block (a b : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (1 - Real.exp (-(a * t))) * (1 - Real.exp (-(b * t))) ^ m

def rate (a b : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  a / (Real.exp (a * t) - 1) + (m : ℝ) * b / (Real.exp (b * t) - 1)

def ratePrime (a b : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  -(a ^ 2) * Real.exp (a * t) / (Real.exp (a * t) - 1) ^ 2 -
    (m : ℝ) * b ^ 2 * Real.exp (b * t) / (Real.exp (b * t) - 1) ^ 2

def score (a b : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  rate a b m t + ratePrime a b m t / rate a b m t

private theorem exp_sub_one_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 < Real.exp (a * t) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha ht))

private theorem factor_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 < 1 - Real.exp (-(a * t)) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha ht)))

private theorem factor_deriv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => 1 - Real.exp (-(a * x)))
      ((1 - Real.exp (-(a * t))) * (a / (Real.exp (a * t) - 1))) t := by
  have hd : Real.exp (a * t) - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos ha ht)
  have he : HasDerivAt (fun x : ℝ => Real.exp (-(a * x)))
      (Real.exp (-(a * t)) * (-a)) t := by
    refine (((hasDerivAt_id' t).const_mul a).neg.exp).congr_deriv ?_
    simp
  apply (he.const_sub 1).congr_deriv
  simp only [Real.exp_neg]
  field_simp [Real.exp_ne_zero, hd]

private theorem power_deriv {f : ℝ → ℝ} {c t : ℝ}
    (h : HasDerivAt f (f t * c) t) (m : ℕ) :
    HasDerivAt (fun x : ℝ => f x ^ m) (f t ^ m * (m : ℝ) * c) t := by
  induction m with
  | zero => simpa using (hasDerivAt_const t (1 : ℝ))
  | succ m ih =>
      simp only [pow_succ, Nat.cast_succ]
      refine (ih.mul h).congr_deriv ?_
      ring

theorem block_pos {a b t : ℝ} (m : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    0 < block a b m t := by
  exact mul_pos (factor_pos ha ht) (pow_pos (factor_pos hb ht) m)

theorem rate_pos {a b t : ℝ} (m : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    0 < rate a b m t := by
  exact add_pos_of_pos_of_nonneg (div_pos ha (exp_sub_one_pos ha ht))
    (div_nonneg (mul_nonneg (Nat.cast_nonneg m) hb.le) (exp_sub_one_pos hb ht).le)

theorem block_deriv {a b t : ℝ} (m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    HasDerivAt (block a b m) (block a b m t * rate a b m t) t := by
  have ha' := factor_deriv ha ht
  have hb' := power_deriv (factor_deriv hb ht) m
  refine (ha'.mul hb').congr_deriv ?_
  unfold block rate
  ring

theorem rate_deriv {a b t : ℝ} (m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    HasDerivAt (rate a b m) (ratePrime a b m t) t := by
  have hda : Real.exp (a * t) - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos ha ht)
  have hdb : Real.exp (b * t) - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos hb ht)
  have hea : HasDerivAt (fun x : ℝ => Real.exp (a * x) - 1)
      (Real.exp (a * t) * a) t := by
    refine (((hasDerivAt_id' t).const_mul a).exp.sub_const 1).congr_deriv ?_
    simp
  have heb : HasDerivAt (fun x : ℝ => Real.exp (b * x) - 1)
      (Real.exp (b * t) * b) t := by
    refine (((hasDerivAt_id' t).const_mul b).exp.sub_const 1).congr_deriv ?_
    simp
  refine (((hasDerivAt_const t a).div hea hda).add
    ((hasDerivAt_const t ((m : ℝ) * b)).div heb hdb)).congr_deriv ?_
  unfold ratePrime
  ring

theorem density_pos {a b t : ℝ} (m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    0 < deriv (block a b m) t := by
  rw [(block_deriv m ha hb ht).deriv]
  exact mul_pos (block_pos m ha hb ht) (rate_pos m ha hb ht)

theorem density_deriv {a b t : ℝ} (m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    HasDerivAt (deriv (block a b m))
      (deriv (block a b m) t * score a b m t) t := by
  have hlocal : deriv (block a b m) =ᶠ[𝓝 t]
      (fun x : ℝ => block a b m x * rate a b m x) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact (block_deriv m ha hb hx).deriv
  have hprod := (block_deriv m ha hb ht).mul (rate_deriv m ha hb ht)
  have hr : rate a b m t ≠ 0 := ne_of_gt (rate_pos m ha hb ht)
  apply (hprod.congr_of_eventuallyEq hlocal).congr_deriv
  rw [(block_deriv m ha hb ht).deriv]
  unfold score
  field_simp [hr]

#print axioms block_pos
#print axioms rate_pos
#print axioms block_deriv
#print axioms rate_deriv
#print axioms density_pos
#print axioms density_deriv

end ParallelRates
