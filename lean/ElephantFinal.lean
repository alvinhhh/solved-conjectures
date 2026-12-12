import ElephantWalk
import ElephantRealBridge
import ElephantBridge
import Mathlib.Probability.Distributions.Gaussian.Basic

open MeasureTheory ProbabilityTheory ElephantWalk ElephantMoment Filter
open scoped Topology
noncomputable section
namespace Elephant.RemarkTwo

/-- The paper indexes the innovations and steps starting at 1. Here the index starts at 0.
    T n still sums exactly n terms. Only the allowed endpoint α = 1 is needed. -/
structure Admissible (q : Param) (α : ℝ) (U : Measure ℝ) [IsProbabilityMeasure U] : Prop where
  full : α = 1
  p_bounds : 3/4 < (q.p : ℝ) ∧ (q.p : ℝ) < 1
  exponent : (2*(q.p : ℝ)-1)*α = q.a
  range_a : 1/2 < q.a ∧ q.a < 1
  square : ∀ n, MemLp (xi n) 2 (joint q U)
  strict : (∫ ω, xi 0 ω ∂joint q U)^2 < ∫ ω, (xi 0 ω)^2 ∂joint q U
  innovation_laws : ∀ n, HasLaw (xi n) U (joint q U)
  innovation_independence : iIndepFun xi (joint q U)
  sampling : ∀ n, HasLaw (draw n)
    ((parentLaw n).prod (bernoulliMeasure true false q.p)) (joint q U)
  parent : ∀ n (i : Fin (n+1)), (parentLaw n).real {i} = (n+1:ℝ)⁻¹
  probability_plus : (bernoulliMeasure true false q.p).real {true} = (q.p:ℝ) * α
  probability_minus : (bernoulliMeasure true false q.p).real {false} = (1-(q.p:ℝ)) * α
  sampling_independence : iIndepFun draw (joint q U)
  independent_sequences : IndepFun (fun ω i => xi i ω) (fun ω n => draw n ω) (joint q U)
  first : ∀ ω, X 0 ω = xi 0 ω
  update : ∀ n ω, X (n+1) ω =
    if (draw n ω).2 then X (draw n ω).1.val ω else -X (draw n ω).1.val ω
  position : ∀ n ω, T n ω = ∑ i ∈ Finset.range n, X i ω

/-- The almost sure convergence in Theorem 3(iii), with its original centering. -/
def Converges (q : Param) (α : ℝ) (U : Measure ℝ) [IsProbabilityMeasure U]
    (L : Sample → ℝ) : Prop :=
  ∀ᵐ ω ∂joint q U, Tendsto (fun n : ℕ => (n:ℝ)^(1-q.a) *
    (T n ω / (n:ℝ) - (1-α)*(∫ z, xi 0 z ∂joint q U)/(1-q.a))) atTop (𝓝 (L ω))

structure Counterexample (q : Param) (α : ℝ) (U : Measure ℝ) [IsProbabilityMeasure U]
    : Prop extends Admissible q α U where
  innovation_form : ∃ (Y : Measure ℝ) (ρ : ℝ), IsProbabilityMeasure Y ∧ 0 < ρ ∧ U = xiLaw Y ρ
  centered_innovations : ∀ n, (∫ ω, xi n ω ∂joint q U) = 0
  variance_positive : ∀ n, 0 < variance (xi n) (joint q U)
  variance_formula : ∀ n, variance (xi n) (joint q U) =
    (2*q.a-1)*Real.Gamma (1+2*q.a)/(2*q.a)
  law_strict : (∫ x, x ∂U)^2 < ∫ x, x^2 ∂U
  law_square : MemLp id 2 U
  law_variance : 0 < variance id U
  coupling : ∀ n ω, T n ω = xi 0 ω * ∑ i ∈ Finset.range n, step ω.2 i
  normalized : ∀ᵐ ω ∂joint q U, Tendsto (fun n : ℕ => T n ω / (n:ℝ)^q.a)
    atTop (𝓝 (ElephantWalk.limit q ω))
  convergence : Converges q α U (ElephantWalk.limit q)
  gaussian : HasLaw (ElephantWalk.limit q) (gaussianReal 0 1) (joint q U)
  limit_square : MemLp (ElephantWalk.limit q) 2 (joint q U)
  limit_mean : (∫ ω, ElephantWalk.limit q ω ∂joint q U) = 0
  limit_variance : variance (ElephantWalk.limit q) (joint q U) = 1

theorem paper_scale (q : Param) (U : Measure ℝ) [IsProbabilityMeasure U] :
    Converges q 1 U (ElephantWalk.limit q) := by
  filter_upwards [walk_limit q U] with ω hω
  apply hω.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [sub_self, zero_mul, zero_div, sub_zero, Real.rpow_sub hn', Real.rpow_one]
  field_simp

/-- The index-two recurrence fixes the innovation scale for a unit-variance limit. -/
theorem inverse_second (q : Param) :
    1 / (∫ w, w^2 ∂WLaw q) = (2*q.a-1)*Real.Gamma (1+2*q.a)/(2*q.a) := by
  have ha : 0 < q.a := by linarith [q.lower]
  have hr := recurrence q 2
  norm_num [Finset.sum_range_succ, show Even 2 from ⟨1,rfl⟩] at hr
  have h : (2*q.a-1) * m q 2 = q.a := by linarith only [hr]
  rw [(moments q 2).2] at h
  norm_num [Nat.factorial, show q.a * 2 = 2 * q.a by ring] at h
  have h' : (2*q.a-1)*Real.Gamma (1+2*q.a)*(∫ w, w^2 ∂WLaw q) = 2*q.a := by
    linear_combination 2*h
  have hn : (∫ w, w^2 ∂WLaw q) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h'
    linarith
  exact (div_eq_div_iff hn (by positivity : 2*q.a ≠ 0)).mpr (by rw [one_mul, h'])

theorem from_inputs (q : Param) {Y : Measure ℝ} [IsProbabilityMeasure Y]
    {ρ : ℝ} {D : ℝ → ℝ} (h : Inputs (WLaw q) Y q.a ρ D) :
    Counterexample q 1 (xiLaw Y ρ) := by
  let U := xiLaw Y ρ
  have hi := xi_law q U
  have hg : HasLaw (ElephantWalk.limit q) (gaussianReal 0 1) (joint q U) :=
    h.hasLaw_mul (hi 0) (W_law q U) (independent_W q U)
  have hs : (∫ ω, xi 0 ω ∂joint q U)^2 < ∫ ω, (xi 0 ω)^2 ∂joint q U := by
    have he : (∫ ω, (xi 0 ω)^2 ∂joint q U) = ∫ x, x^2 ∂U :=
      (hi 0).integral_comp (f := fun x : ℝ => x^2) (by fun_prop)
    rw [(hi 0).integral_eq, he]
    exact h.strict_moments
  have ha : Admissible q 1 U := by
    obtain ⟨hl,hu,he⟩ := parameters q
    exact ⟨rfl, ⟨hl,hu⟩, he, ⟨q.lower,q.upper⟩, fun n => (hi n).memLp h.xi_variance.1,
      hs, hi, iid q U, draw_law q U, parent_mass,
      by simp, by simp,
      draws q U, independent q U, X_first, X_next, fun _ _ => rfl⟩
  exact ⟨ha, ⟨Y,ρ,inferInstance,h.rho_pos,rfl⟩, fun n => (hi n).integral_eq.trans (xi_mean Y ρ),
    fun n => h.xi_variance.2.2.trans_eq (hi n).variance_eq.symm,
    fun n => (hi n).variance_eq.trans (h.xi_variance.2.1.trans (inverse_second q)),
    h.strict_moments, h.xi_variance.1, h.xi_variance.2.2, ElephantWalk.coupling,
    walk_limit q U, paper_scale q U, hg, hg.memLp (memLp_id_gaussianReal' 2 (by simp)),
    hg.integral_eq.trans integral_id_gaussianReal, by rw [hg.variance_eq]; simp⟩

/-- For every sufficiently large exponent strictly below one, the canonical sample
    space carries a fully reinforced walk with iid innovations and a standard normal limit. -/
theorem counterexamples :
    ∃ a₀ : ℝ, 3/4 < a₀ ∧ a₀ < 1 ∧ ∀ a : ℝ, a₀ < a → a < 1 →
      ∃ q : Param, q.a = a ∧ ∃ U : Measure ℝ, ∃ _ : IsProbabilityMeasure U,
        Counterexample q 1 U := by
  obtain ⟨a₀,hl,hu,hi⟩ := Interpolation.real_interpolation_full
  refine ⟨a₀,hl,hu,?_⟩
  intro a ha hb
  let q : Param := ⟨a,by linarith,hb⟩
  obtain ⟨ρ,d,w,hρ,hc,hr,hd,hw,hs,_,_,he⟩ :=
    hi a ha hb (m q) (m_zero q) (m_one q) (recurrence q)
  have hm (n : ℕ) := (he n).trans (congrArg (fun x : ℝ => x / ρ^(2*n)) (moments q (2*n)).2)
  obtain ⟨Y,hY,hI,_,_,_⟩ := Elephant.Bridge.gaussian_of_interpolation
    (W := WLaw q) (a := a) (le_of_lt (hl.trans ha)) hb.le hρ hc hr hd hw hs hm
  let : IsProbabilityMeasure Y := hY
  exact ⟨q,rfl,xiLaw Y ρ,inferInstance,from_inputs q hI⟩

/-- One counterexample at a strict interior exponent and memory probability. -/
theorem counterexample :
    ∃ q : Param, 3/4 < q.a ∧ q.a < 1 ∧ ∃ U : Measure ℝ, ∃ _ : IsProbabilityMeasure U,
      Counterexample q 1 U := by
  obtain ⟨a₀,hl,hu,hi⟩ := counterexamples
  obtain ⟨q,hq,hU⟩ := hi ((a₀+1)/2) (by linarith) (by linarith)
  exact ⟨q,by linarith,q.upper,hU⟩

/-- Uniqueness of the almost sure limit identifies any version used in Theorem 3. -/
theorem Counterexample.any_limit {q : Param} {U : Measure ℝ} [IsProbabilityMeasure U]
    (e : Counterexample q 1 U) {L : Sample → ℝ} (hL : Converges q 1 U L) :
    HasLaw L (gaussianReal 0 1) (joint q U) := by
  apply e.gaussian.congr
  filter_upwards [hL, e.convergence] with ω h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

/-- Even the restriction of the conjecture to the allowed full-reinforcement case fails. -/
theorem remark_two_false :
    ¬ (∀ (q : Param) (U : Measure ℝ) [IsProbabilityMeasure U] (L : Sample → ℝ),
      Admissible q 1 U → MemLp L 2 (joint q U) → Converges q 1 U L →
      ¬ IsGaussian ((joint q U).map L)) := by
  intro h
  obtain ⟨q,_,_,U,hU,e⟩ := counterexample
  let : IsProbabilityMeasure U := hU
  apply h q U (ElephantWalk.limit q) e.toAdmissible e.limit_square e.convergence
  rw [e.gaussian.map_eq]
  infer_instance

end Elephant.RemarkTwo

#print axioms Elephant.RemarkTwo.counterexamples
#print axioms Elephant.RemarkTwo.counterexample
#print axioms Elephant.RemarkTwo.Counterexample.any_limit
#print axioms Elephant.RemarkTwo.remark_two_false
