import JacobiPolys
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Order.Interval.Set.Infinite

/-! Realization by a finite measure and nondegeneracy on all polynomials. -/

noncomputable section
open Polynomial Set MeasureTheory

namespace JacobiCritical

def weight (b : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-1:ℝ) 1)).withDensity fun x => ENNReal.ofReal (1 / (x^2+b))

private theorem density_continuous {b : ℝ} (hb : 0 < b) :
    Continuous (fun x : ℝ => 1 / (x^2 + b)) :=
  continuous_const.div (by fun_prop) fun _ => by positivity

theorem finite {b : ℝ} (hb : 0 < b) : IsFiniteMeasure (weight b) := by
  have hi : Integrable (fun x : ℝ => 1 / (x^2+b)) (volume.restrict (Icc (-1:ℝ) 1)) :=
    (density_continuous hb).integrableOn_Icc
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (.of_forall fun _ => by positivity)).2 hi

theorem weight_integrable {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (weight b) := by
  unfold weight
  rw [integrable_withDensity_iff (density_continuous hb).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : ∀ x : ℝ, (ENNReal.ofReal (1 / (x^2+b))).toReal = 1 / (x^2+b) :=
    fun _ => ENNReal.toReal_ofReal (by positivity)
  simp_rw [e]
  exact (hg.mul (density_continuous hb)).integrableOn_Icc

theorem integrate {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ x, g x ∂weight b) = ∫ x in (-1:ℝ)..1, g x / (x^2+b) := by
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul
    (density_continuous hb).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1 / (x^2+b)), smul_eq_mul]
  ring

theorem square_positive {b : ℝ} (hb : 0 < b) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < ∫ x, p.eval x ^ 2 ∂weight b := by
  have hn : ∃ x ∈ Icc (-1:ℝ) 1, p.eval x ≠ 0 := by
    by_contra! he
    exact hp (p.eq_zero_of_infinite_isRoot
      ((Set.Icc_infinite (by norm_num : (-1:ℝ) < 1)).mono fun x hx => he x hx))
  obtain ⟨x,hx,hp'⟩ := hn
  have hc : Continuous (fun t : ℝ => p.eval t ^ 2 / (t^2+b)) :=
    (p.continuous.pow 2).div (by fun_prop) fun _ => by positivity
  rw [integrate hb]
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1:ℝ) < 1) (continuousOn_const (c := (0:ℝ))) hc.continuousOn
    (fun t _ => by positivity) ⟨x, hx, div_pos (sq_pos_of_ne_zero hp') (by positivity)⟩
  simpa using h

/-- Ordinary orthogonality through degree six, including integrability. -/
def Vanishes (b : ℝ) (p : ℝ[X]) : Prop :=
  ∀ k : ℕ, k < 7 →
    Integrable (fun x => p.eval x * x^k) (weight b) ∧
    (∫ x, p.eval x * x^k ∂weight b) = 0

/-- The two degree-seven orthogonality conditions for the reciprocal quadratic density. -/
def Admissible (b : ℝ) (p q : ℝ[X]) : Prop :=
  0 < b ∧ (rho b).natDegree = 2 ∧ (∀ x : ℝ, 0 < (rho b).eval x) ∧
  IsFiniteMeasure (weight b) ∧ (∀ r : ℝ[X], r ≠ 0 → 0 < ∫ x, r.eval x ^ 2 ∂weight b) ∧
  p.Monic ∧ p.natDegree = 7 ∧ q.Monic ∧ q.natDegree = 7 ∧
  Vanishes b p ∧ jacobi q = C (-56) * p ∧ Vanishes b (jacobi q)

theorem admissible {b c : ℝ} (hb : 0 < b) (he : J7 b + c * J5 b = 0) (d : ℝ) :
    Admissible b (P c) (Q c d) := by
  obtain ⟨hr,hp⟩ := denominator hb
  obtain ⟨hL,hLn⟩ := ordinary_degree c
  obtain ⟨hQ,hQn,_⟩ := differential_degree c d
  refine ⟨hb, hr, hp, finite hb, fun _ hr' => square_positive hb hr', hL, hLn, hQ, hQn,
    ?_, operator_equation c d, ?_⟩
  · intro k hk
    refine ⟨weight_integrable hb ((P c).continuous.mul (continuous_id.pow k)), ?_⟩
    rw [integrate hb]
    exact orthogonal hb he k hk
  · intro k hk
    refine ⟨weight_integrable hb ((jacobi (Q c d)).continuous.mul (continuous_id.pow k)), ?_⟩
    rw [integrate hb]
    exact differential_orthogonal hb he d k hk

#print axioms weight
#print axioms finite
#print axioms weight_integrable
#print axioms integrate
#print axioms square_positive
#print axioms Vanishes
#print axioms Admissible
#print axioms admissible

end JacobiCritical
