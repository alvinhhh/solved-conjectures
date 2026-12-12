import ElephantWeak
import ElephantTruncate
import ElephantEuler

open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace Elephant.GammaLaw

/-- A joint law for all nonnegative Laplace parameters, obtained without choosing
    a coupling of the approximants or any random variables on a common space. -/
theorem limit_law {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (h : ∀ n, Realized (F n))
    (ht : ∀ s, -1 ≤ s → Tendsto (fun n => F n s) atTop (𝓝 (G s))) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ s : ℝ, 0 ≤ s →
      Integrable (fun y => exp (-s*y)) μ ∧
      (∫ y, exp (-s*y) ∂μ) = G s := by
  unfold Realized at h
  choose P hP using h
  have hp (n : ℕ) : Integrable (fun x => exp x) (P n : Measure ℝ) ∧
      (∫ x, exp x ∂(P n : Measure ℝ)) = F n (-1) := by
    simpa only [neg_neg, one_mul] using hP n (-1) le_rfl
  have hm (n : ℕ) : Integrable (fun x => exp (-x)) (P n : Measure ℝ) ∧
      (∫ x, exp (-x) ∂(P n : Measure ℝ)) = F n 1 := by
    simpa only [neg_one_mul] using hP n 1 (by norm_num)
  obtain ⟨B,hB⟩ := ((ht (-1) le_rfl).add (ht 1 (by norm_num))).bddAbove_range
  obtain ⟨Q,φ,hφ,hQ⟩ := select_limit P B (fun n => (hp n).1.add (hm n).1)
    (fun n => by
      rw [integral_add (hp n).1 (hm n).1, (hp n).2, (hm n).2]
      exact hB (mem_range_self n))
  refine ⟨Q, inferInstance, ?_⟩
  intro s hs
  have h1 : -1 ≤ s := by linarith
  have h2 : -1 ≤ 2*s := by linarith
  have he : (fun y : ℝ => exp (-s*y)^2) = (fun y => exp (-(2*s)*y)) := by
    ext y
    rw [sq, ← exp_add]
    congr 1
    ring
  refine transfer hQ (f := fun y => exp (-s*y)) (by fun_prop)
    (fun y => (exp_pos _).le) (B := G (2*s))
    (fun n => (hP (φ n) s h1).1) ?_ ?_ ?_
  · rw [he]
    exact fun n => (hP (φ n) (2*s) h2).1
  · exact ((ht s h1).comp hφ.tendsto_atTop).congr fun n => (hP (φ n) s h1).2.symm
  · rw [he]
    exact ((ht (2*s) h2).comp hφ.tendsto_atTop).congr fun n => (hP (φ n) (2*s) h2).2.symm

/-- A probability law with the required ratio of Gamma functions as its transform. -/
theorem gamma_law {a : ℝ} (ha : 3/4 ≤ a) (ha' : a ≤ 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ s : ℝ, 0 ≤ s →
      Integrable (fun y => exp (-s*y)) μ ∧
      (∫ y, exp (-s*y) ∂μ) = Gamma (3+a*s) / (2 * Gamma (2+s/2)) :=
  limit_law (G := ratio a) (approx_realized ha ha') (approx_limit a)

end Elephant.GammaLaw
