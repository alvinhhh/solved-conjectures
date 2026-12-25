import PowersAnswer

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

open MeasureTheory ProbabilityTheory

/-- Zero is included because the zeroth power is constant. -/
def spectrum (μ : Measure ℝ) : Set ℝ :=
  {r : ℝ | r = 0 ∨ Unimodal (μ.map (fun x : ℝ => x ^ r))}

private theorem tilt_closed (H : ℝ → ℝ) (h x y z : ℝ) :
    IsClosed {r : ℝ | r = 0 ∨
      (window H h x * exp (r*y) ≤ window H h y * exp (r*x) ∨
       window H h z * exp (r*y) ≤ window H h y * exp (r*z))} := by
  apply IsClosed.union (s₁ := ({0} : Set ℝ)) isClosed_singleton
  exact (isClosed_le (f := fun r : ℝ => window H h x * exp (r*y))
    (g := fun r => window H h y * exp (r*x)) (by fun_prop) (by fun_prop)).union
    (isClosed_le (f := fun r : ℝ => window H h z * exp (r*y))
      (g := fun r => window H h y * exp (r*z)) (by fun_prop) (by fun_prop))

theorem closed_spectrum (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x) :
    IsClosed (spectrum μ) := by
  let ν := μ.map log
  let H : ℝ → ℝ := cdf ν
  rw [← closure_subset_iff_isClosed]
  intro r mr
  rcases eq_or_ne r 0 with er|nr
  · exact Or.inl er
  refine Or.inr ((real_power μ hp nr).mpr ?_)
  apply mode_of_windows (strict_axis nr) (continuous_axis r) (monotone_cdf ν)
    (cdf ν).right_continuous
  intro h hh x y z xy yz
  have sub : spectrum μ ⊆ {q : ℝ | q = 0 ∨
      (window H h x * exp (q*y) ≤ window H h y * exp (q*x) ∨
       window H h z * exp (q*y) ≤ window H h y * exp (q*z))} := by
    intro q mq
    rcases eq_or_ne q 0 with e|nq
    · exact Or.inl e
    have s := sliding nq hh ((real_power μ hp nq).mp (Or.resolve_left mq nq)) x y z xy yz
    exact Or.inr (s.imp (tilt_chord nq hh H x y).mp (tilt_chord nq hh H z y).mp)
  exact ((Or.resolve_left (closure_minimal sub (tilt_closed H h x y z) mr) nr).imp
    (tilt_chord nr hh H x y).mpr (tilt_chord nr hh H z y).mpr)


end PowerLaw

#print axioms PowerLaw.spectrum
#print axioms PowerLaw.closed_spectrum
