import HungProfile

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace HungBridge

open HungBeta HungProfile MeasureTheory

variable {d : ℕ}

/-- The normalized marginal integral for the order statistic at rank i. -/
def betaMean (f : ℝ → ℝ) (i n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1, f t * (t ^ (i - 1) * (1 - t) ^ (n - i))) /
    (∫ t in (0 : ℝ)..1, t ^ (i - 1) * (1 - t) ^ (n - i))

/-- The normalized integral for adjacent ranks, with the smaller argument first. -/
def triangleMean (f : ℝ → ℝ → ℝ) (i n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..t,
    f u t * (u ^ (i - 1) * (1 - t) ^ (n - i - 1))) /
    (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..t,
      u ^ (i - 1) * (1 - t) ^ (n - i - 1))

private theorem weighted_integral {α : Type} [Fintype α] (b : ℝ)
    (c : α → ℝ) (f : α → ℝ → ℝ) (hf : ∀ j, Continuous (f j)) :
    (∑ j, c j * (∫ t in (0 : ℝ)..b, f j t)) =
      ∫ t in (0 : ℝ)..b, ∑ j, c j * f j t := by
  rw [intervalIntegral.integral_finsetSum (f := fun j t => c j * f j t)]
  · simp only [intervalIntegral.integral_const_mul]
  · intro j _
    exact (continuous_const.mul (hf j)).intervalIntegrable _ _

private theorem beta_sum {α : Type} [Fintype α] (c : α → ℝ) (r : α → ℕ) (i n : ℕ) :
    (∑ j, c j * moment i n (r j)) =
      betaMean (fun t => ∑ j, c j * t ^ r j) i n := by
  unfold moment betaMean
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [weighted_integral 1 c (fun j t => t ^ (i - 1 + r j) * (1 - t) ^ (n - i))
    (by intro j; fun_prop)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [pow_add]
  ring

private theorem inner_continuous (i n r s : ℕ) :
    Continuous (fun t : ℝ =>
      ∫ u in (0 : ℝ)..t, u ^ (i - 1 + r) * t ^ s * (1 - t) ^ (n - i - 1)) := by
  simp only [intervalIntegral.integral_mul_const, _root_.integral_pow, div_eq_mul_inv]
  fun_prop

private theorem triangle_sum {α : Type} [Fintype α] (c : α → ℝ)
    (r s : α → ℕ) (i n : ℕ) :
    (∑ j, c j * joint i n (r j) (s j)) =
      triangleMean (fun u t => ∑ j, c j * (u ^ r j * t ^ s j)) i n := by
  unfold joint triangleMean
  simp only [pow_zero, mul_one, ← mul_div_assoc, ← Finset.sum_div]
  rw [weighted_integral 1 c (fun j t =>
    ∫ u in (0 : ℝ)..t, u ^ (i - 1 + r j) * t ^ s j * (1 - t) ^ (n - i - 1))
    (fun j => inner_continuous i n (r j) (s j))]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [weighted_integral t c
    (fun j u => u ^ (i - 1 + r j) * t ^ s j * (1 - t) ^ (n - i - 1))
    (by intro j; fun_prop)]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [pow_add]
  ring

private theorem quant_mul (p : Fin d → ℝ × ℕ) (u t : ℝ) :
    quant p u * quant p t =
      ∑ k : Fin d × Fin d, (p k.1).1 * (p k.2).1 * (u ^ (p k.1).2 * t ^ (p k.2).2) := by
  unfold quant
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  ring

theorem avg_eq_integral (p : Fin d → ℝ × ℕ) (i n : ℕ) :
    avg p i n = betaMean (quant p) i n :=
  beta_sum (fun j => (p j).1) (fun j => (p j).2) i n

theorem variance_eq_integral (p : Fin d → ℝ × ℕ) (i n : ℕ) :
    variance p i n =
      betaMean (fun t => quant p t ^ 2) i n - (betaMean (quant p) i n) ^ 2 := by
  unfold variance
  rw [avg_eq_integral, ← Fintype.sum_prod_type']
  rw [beta_sum (fun k : Fin d × Fin d => (p k.1).1 * (p k.2).1)
    (fun k => (p k.1).2 + (p k.2).2) i n]
  simp only [sq, quant_mul, pow_add]

theorem covariance_eq_integral (p : Fin d → ℝ × ℕ) (i n : ℕ) :
    covariance p i n =
      triangleMean (fun u t => quant p u * quant p t) i n -
        betaMean (quant p) i n * betaMean (quant p) (i + 1) n := by
  unfold covariance
  rw [avg_eq_integral, avg_eq_integral, ← Fintype.sum_prod_type']
  rw [triangle_sum (fun k : Fin d × Fin d => (p k.1).1 * (p k.2).1)
    (fun k => (p k.1).2) (fun k => (p k.2).2) i n]
  simp only [quant_mul]

theorem corr_eq_integral (p : Fin d → ℝ × ℕ) (i n : ℕ) :
    corr p i n =
      (triangleMean (fun u t => quant p u * quant p t) i n -
        betaMean (quant p) i n * betaMean (quant p) (i + 1) n) /
      Real.sqrt ((betaMean (fun t => quant p t ^ 2) i n - (betaMean (quant p) i n) ^ 2) *
        (betaMean (fun t => quant p t ^ 2) (i + 1) n - (betaMean (quant p) (i + 1) n) ^ 2)) := by
  rw [corr, covariance_eq_integral, variance_eq_integral, variance_eq_integral]

#print axioms betaMean
#print axioms triangleMean
#print axioms avg_eq_integral
#print axioms variance_eq_integral
#print axioms covariance_eq_integral
#print axioms corr_eq_integral

end HungBridge
