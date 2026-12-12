import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace Elephant.GammaLaw

/-- Each approximation is defined on a common interval straddling zero. -/
def Represents (μ : Measure ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, -1 ≤ s → Integrable (fun y => exp (-s*y)) μ ∧
    (∫ y, exp (-s*y) ∂μ) = F s

def Realized (F : ℝ → ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure ℝ, Represents μ F

theorem of_zero {F : ℝ → ℝ} {μ : Measure ℝ} (h : Represents μ F) (hz : F 0 = 1) :
    Realized F := by
  have hm : μ.real univ = 1 := by
    simpa [hz, integral_const] using (h 0 (by norm_num)).2
  have hfin : μ univ ≠ ∞ := by
    intro he
    simp [measureReal_def, he] at hm
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hm, ENNReal.ofReal_one]⟩
  exact ⟨⟨μ, hprob⟩, h⟩

theorem point (b : ℝ) : Realized (fun s => exp (-s*b)) := by
  refine ⟨⟨Measure.dirac b, inferInstance⟩, fun s _ => ?_⟩
  exact ⟨integrable_dirac (by simp), integral_dirac (fun y : ℝ => exp (-s*y)) b⟩

theorem Realized.mul {F G : ℝ → ℝ} (hf : Realized F) (hg : Realized G) :
    Realized (fun s => F s * G s) := by
  obtain ⟨μ, hμ⟩ := hf
  obtain ⟨ν, hν⟩ := hg
  let add : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  have hm : Measurable add := by unfold add; fun_prop
  let m := (μ : Measure ℝ).prod (ν : Measure ℝ)
  refine ⟨⟨m.map add, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (by unfold m; infer_instance)⟩, ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := hμ s hs
  obtain ⟨j, hj⟩ := hν s hs
  have he : (fun p => exp (-s * add p)) =
      (fun p : ℝ × ℝ => exp (-s*p.1) * exp (-s*p.2)) := by
    ext p
    rw [← exp_add, ← mul_add]
  change Integrable _ (m.map add) ∧ (∫ y, exp (-s*y) ∂m.map add) = _
  constructor
  · rw [integrable_map_measure (by fun_prop) hm.aemeasurable, Function.comp_def, he]
    exact i.mul_prod j
  · rw [integral_map hm.aemeasurable (by fun_prop), he]
    unfold m
    rw [integral_prod_mul (fun y : ℝ => exp (-s*y)) (fun y : ℝ => exp (-s*y)), hi, hj]

theorem mixture {F G : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hf : Realized F) (hg : Realized G) :
    Realized (fun s => p * F s + (1-p) * G s) := by
  obtain ⟨μ,hμ⟩ := hf
  obtain ⟨ν,hν⟩ := hg
  let m := ENNReal.ofReal p • (μ : Measure ℝ) + ENNReal.ofReal (1-p) • (ν : Measure ℝ)
  have hq := sub_nonneg.mpr hp'
  have hm : IsProbabilityMeasure m := ⟨by
    simp [m, ← ENNReal.ofReal_add hp hq]⟩
  refine ⟨⟨m, hm⟩, ?_⟩
  intro s hs
  obtain ⟨i,hi⟩ := hμ s hs
  obtain ⟨j,hj⟩ := hν s hs
  have i' := i.smul_measure (ENNReal.ofReal_ne_top (r := p))
  have j' := j.smul_measure (ENNReal.ofReal_ne_top (r := 1-p))
  refine ⟨i'.add_measure j', ?_⟩
  change (∫ y, exp (-s*y) ∂m) = _
  rw [integral_add_measure i' j', integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, hi, hj]
  rfl

theorem exponential {u : ℝ} (hu : 1 < u) : Realized (fun s => u / (u+s)) := by
  let w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (u * exp (-u*y))
  have hw : Measurable w := by unfold w; fun_prop
  have hp : 0 < u := by linarith
  refine of_zero (μ := (volume.restrict (Ioi (0 : ℝ))).withDensity w) ?_
    (by simp [hp.ne'])
  intro s hs
  have ht : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), w y < ∞ := by
    exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun y => (w y).toReal • exp (-s*y)) =
      (fun y => u * exp (-(u+s)*y)) := by
    ext y
    simp only [w, ENNReal.toReal_ofReal (mul_nonneg hp.le (exp_pos _).le),
      smul_eq_mul, mul_assoc, ← exp_add, neg_add, add_mul]
  have hn : -(u+s) < 0 := by linarith
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hw ht, he]
    exact (integrableOn_exp_mul_Ioi hn 0).const_mul u
  · rw [integral_withDensity_eq_integral_toReal_smul hw ht, he, integral_const_mul,
      integral_exp_mul_Ioi hn]
    rw [mul_zero, exp_zero, neg_div_neg_eq, mul_one_div]

theorem factor {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    Realized (fun s => (u / (u+s)) * ((v+s) / v)) := by
  have hp : 0 < v := by linarith
  obtain ⟨μ, h⟩ := mixture (p := u / v) (div_nonneg (by linarith) hp.le)
    ((div_le_one hp).mpr huv) (point 0) (exponential hu)
  refine ⟨μ, fun s hs => ⟨(h s hs).1, ?_⟩⟩
  simp only [(h s hs).2, mul_zero, exp_zero]
  have hne : 0 < u+s := by linarith
  field_simp
  ring

theorem finite_product (F : ℕ → ℝ → ℝ) (h : ∀ j, Realized (F j)) (n : ℕ) :
    Realized (fun s => ∏ j ∈ Finset.range n, F j s) := by
  induction n with
  | zero => simpa using point 0
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul (h n)
open Filter
open scoped Topology

/-- Finite Euler products are normalized by the *same* approximation at s = 0. -/
def normSeq (x t : ℝ) (n : ℕ) := GammaSeq (x+t) n / GammaSeq x n

theorem normSeq_eq (x t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    normSeq x t n = exp (log n * t) *
      ∏ j ∈ Finset.range (n+1), (x+j)/(x+t+j) := by
  have hp : 0 < (n : ℝ) := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [normSeq, GammaSeq, GammaSeq, div_div_div_comm, mul_div_mul_right _ _ hf,
      Real.rpow_add hp, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hp x).ne',
      Real.rpow_def_of_pos hp, div_eq_mul_inv, inv_div, Finset.prod_div_distrib]

def piece (a : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  ((3+j)/(3+a*s+j)) * ((2+s/2+j)/(2+j))

theorem piece_realized {a : ℝ} (ha : 3/4 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    Realized (piece a j) := by
  have hp : 0 < a := by linarith
  have hj : 0 ≤ (j : ℝ) := by positivity
  let u := (3+(j : ℝ))/a
  let v := 2*(2+(j : ℝ))
  have hu : 1 < u := (lt_div_iff₀ hp).mpr (by linarith)
  have hv : u ≤ v := (div_le_iff₀ hp).mpr (by unfold v; nlinarith)
  have he : piece a j = (fun s => (u / (u+s)) * ((v+s) / v)) := by
    ext s
    unfold piece
    congr 1
    · rw [← mul_div_mul_left u (u+s) hp.ne', mul_add, show a*u = 3+j by
        unfold u; field_simp]
      ring_nf
    · rw [← mul_div_mul_left (2+s/2+j) (2+j) (by norm_num : (2:ℝ) ≠ 0)]
      unfold v
      ring_nf
  rw [he]
  exact factor hu hv

def approx (a : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  exp (-s * ((1/2-a)*log n)) * ∏ j ∈ Finset.range (n+1), piece a j s

theorem approx_realized {a : ℝ} (ha : 3/4 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    Realized (approx a n) :=
  (point _).mul (finite_product _ (piece_realized ha ha') _)

theorem approx_eq (a s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    approx a n s = normSeq 3 (a*s) n / normSeq 2 (s/2) n := by
  rw [approx, normSeq_eq _ _ hn, normSeq_eq _ _ hn, mul_div_mul_comm, ← exp_sub,
      ← Finset.prod_div_distrib]
  congr 1
  · congr 1
    ring
  · apply Finset.prod_congr rfl
    intro j _
    rw [piece, div_div_eq_mul_div]
    ring

def ratio (a s : ℝ) := Gamma (3+a*s) / (2 * Gamma (2+s/2))

theorem approx_limit (a s : ℝ) (hs : -1 ≤ s) :
    Tendsto (fun n => approx a n s) atTop (𝓝 (ratio a s)) := by
  have h3 : Gamma 3 = 2 := by
    norm_num
  have h2 : Gamma 2 = 1 := by
    norm_num
  have hp := Gamma_pos_of_pos (show 0 < 2+s/2 by linarith)
  have ht := ((GammaSeq_tendsto_Gamma (3+a*s)).div (GammaSeq_tendsto_Gamma 3)
    (by rw [h3]; norm_num)).div ((GammaSeq_tendsto_Gamma (2+s/2)).div
    (GammaSeq_tendsto_Gamma 2) (by rw [h2]; norm_num)) (by rw [h2, div_one]; exact hp.ne')
  rw [h3, h2, div_one] at ht
  unfold ratio
  rw [← div_div]
  refine ht.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (approx_eq a s hn).symm

end Elephant.GammaLaw
