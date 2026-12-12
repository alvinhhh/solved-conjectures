import WalkCore
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal
namespace ElephantWalk

section Fatou
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {A B : ℝ}

omit [IsProbabilityMeasure μ] in
theorem fatou_real (hX : ∀ n, Integrable (X n) μ) (hp : ∀ n ω, 0 ≤ X n ω)
    (hY : Measurable Y) (hYp : ∀ ω, 0 ≤ Y ω)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (ht : Tendsto (fun n => ∫ ω, X n ω ∂μ) atTop (𝓝 A)) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ A := by
  have hle : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ) ≤ ENNReal.ofReal A := by
    refine (lintegral_congr_ae (f := fun ω => ENNReal.ofReal (Y ω))
      (g := fun ω => liminf (fun n => ENNReal.ofReal (X n ω)) atTop) ?_).le.trans ?_
    · filter_upwards [h] with ω hω using (ENNReal.tendsto_ofReal hω).liminf_eq.symm
    refine (lintegral_liminf_le' (f := fun n ω => ENNReal.ofReal (X n ω))
      (fun n => (hX n).aemeasurable.ennreal_ofReal)).trans_eq ?_
    simp_rw [← fun n => ofReal_integral_eq_lintegral_ofReal (hX n) (ae_of_all _ (hp n))]
    exact (ENNReal.tendsto_ofReal ht).liminf_eq
  have hI : Integrable Y μ :=
    ⟨hY.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hYp)).mpr
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hYp)] at hle
  have hA : 0 ≤ A := ge_of_tendsto ht (Eventually.of_forall fun n =>
    integral_nonneg (f := X n) (μ := μ) (hp n))
  exact ⟨hI, (ENNReal.ofReal_le_ofReal_iff hA).mp hle⟩

theorem moment_transfer (hX : ∀ n, Integrable (X n) μ)
    (hX2 : ∀ n, Integrable (fun ω => X n ω ^ 2) μ) (hY : Measurable Y)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (ht : Tendsto (fun n => ∫ ω, X n ω ∂μ) atTop (𝓝 A))
    (ht2 : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂μ) atTop (𝓝 B)) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) = A := by
  have sq := fatou_real hX2 (fun n ω => sq_nonneg _) (hY.pow_const 2)
    (fun ω => sq_nonneg _) (h.mono fun ω hw => hw.pow 2) ht2
  have hI := ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr sq.1).integrable
    (by norm_num)
  have lin (Z : Ω → ℝ) (hz : Integrable Z μ) (hz2 : Integrable (fun ω => Z ω^2) μ) (c : ℝ) :
      (∫ ω, Z ω^2 + 2*c*Z ω + c^2 ∂μ) =
        (∫ ω, Z ω^2 ∂μ) + 2*c*(∫ ω, Z ω ∂μ) + c^2 := by
    have hh : Integrable (fun ω => Z ω^2 + 2*c*Z ω) μ := hz2.add (hz.const_mul (2*c))
    rw [integral_add hh (integrable_const _),
      integral_add hz2 (hz.const_mul _), integral_const_mul]
    simp
  have bound (c : ℝ) : (∫ ω, Y ω^2 ∂μ) + 2*c*(∫ ω, Y ω ∂μ) + c^2 ≤ B+2*c*A+c^2 := by
    rw [← lin Y hI sq.1]
    refine (fatou_real (μ := μ) (Y := fun ω => Y ω^2 + 2*c*Y ω + c^2)
      (A := B+2*c*A+c^2) (X := fun n ω => X n ω^2 + 2*c*X n ω + c^2)
      (fun n => ((hX2 n).add ((hX n).const_mul _)).add (integrable_const _))
      (fun n ω => by nlinarith [sq_nonneg (X n ω+c)]) (by fun_prop)
      (fun ω => by nlinarith [sq_nonneg (Y ω+c)]) ?_ ?_).2
    · filter_upwards [h] with ω hw
      exact ((hw.pow 2).add (hw.const_mul (2*c))).add_const _
    · simp_rw [fun n => lin (X n) (hX n) (hX2 n) c]
      exact (ht2.add (ht.const_mul (2*c))).add_const _
  refine ⟨hI, ?_⟩
  by_contra hn
  let c := (B + 1) / (2*((∫ ω, Y ω ∂μ)-A))
  have he : c * (2*((∫ ω, Y ω ∂μ)-A)) = B+1 :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hn))
  have hy : 0 ≤ ∫ ω, Y ω^2 ∂μ := integral_nonneg (fun ω => sq_nonneg (Y ω))
  linarith [bound c]

end Fatou

def W (q : Param) (ω : Path) :=
  filt.limitProcess (M q) (law q) ω * (1/Real.Gamma (1+q.a))

@[fun_prop] theorem W_meas (q : Param) : Measurable (W q) :=
  ((Filtration.stronglyMeasurable_limitProcess (𝓕 := filt) (X := M q) (P := law q)).measurable.mono
    (iSup_le fun n => filt.le n) le_rfl).mul_const _

theorem M_bound (q : Param) : ∃ C : NNReal, ∀ n, eLpNorm (M q n) 1 (law q) ≤ C := by
  have ha := a_pos q
  have hg := Real.Gamma_pos_of_pos (show 0 < 1+q.a by positivity)
  have ht := ((raw_leading q 2).limit (by positivity)).div ((H_limit ha.le).pow 2)
    (pow_ne_zero _ (one_div_ne_zero hg.ne'))
  have h' : Tendsto (fun n => raw q 2 n / (H q.a n)^2) atTop
      (𝓝 ((coeff q 2 / Real.Gamma (1+q.a*↑(2:ℕ))) / (1/Real.Gamma (1+q.a))^2)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply, Real.rpow_mul_natCast (Nat.cast_nonneg n),div_pow]
    have hpn : (0:ℝ) < n := by exact_mod_cast hn
    have hh := H_pos ha.le n
    field_simp
  obtain ⟨B,hB⟩ := h'.bddAbove_range
  refine ⟨Real.toNNReal (B+1), fun n => ?_⟩
  have hI : Integrable (M q n) (law q) := int_pos q n (fun x => x / H q.a n)
  have hI2 : Integrable (fun ω => M q n ω ^ 2) (law q) := int_pos q n (fun x => (x / H q.a n)^2)
  rw [eLpNorm_one_eq_lintegral_enorm hI.1, ← ofReal_integral_norm_eq_lintegral_enorm hI]
  change _ ≤ ENNReal.ofReal (B+1)
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (integral_mono hI.norm (hI2.add (integrable_const (1:ℝ))) ?_) ?_
  · intro ω
    simp only [Real.norm_eq_abs,Pi.add_apply]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (M q n ω + 1)], by nlinarith [sq_nonneg (M q n ω - 1)]⟩
  · simp only [Pi.add_apply]
    rw [integral_add hI2 (integrable_const _)]
    simp only [M,div_pow,integral_div,integral_const,probReal_univ,one_smul]
    exact add_le_add (show raw q 2 n / H q.a n ^ 2 ≤ B from hB ⟨n,rfl⟩) le_rfl

def scaled (q : Param) (n : ℕ) (ω : Path) := pos n ω / (n:ℝ)^q.a

theorem scaled_ae (q : Param) :
    ∀ᵐ ω ∂law q, Tendsto (fun n => scaled q n ω) atTop (𝓝 (W q ω)) := by
  obtain ⟨C,hC⟩ := M_bound q
  filter_upwards [(mart q).submartingale.ae_tendsto_limitProcess hC] with ω hw
  refine (hw.mul (H_limit (a_pos q).le)).congr' (Eventually.of_forall fun n => ?_)
  change M q n ω * (H q.a n / (n:ℝ)^q.a) = scaled q n ω
  unfold M scaled
  rw [← mul_div_assoc,div_mul_cancel₀ _ (H_pos (a_pos q).le n).ne']

theorem position_ae (q : Param) :
    ∀ᵐ ω ∂law q, Tendsto
      (fun n : ℕ => (∑ i ∈ range n, step ω i) / (n:ℝ)^q.a) atTop (𝓝 (W q ω)) := by
  filter_upwards [scaled_ae q] with ω hw
  rw [← tendsto_add_atTop_iff_nat 1]
  have ht := hw.mul ((tendsto_natCast_div_add_atTop (1:ℝ)).rpow_const
    (p := q.a) (by left; norm_num))
  rw [Real.one_rpow,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [scaled,pos,Nat.cast_add,Nat.cast_one,Real.div_rpow hn'.le (by positivity : (0:ℝ) ≤ n+1)]
  field_simp

def WLaw (q : Param) := (law q).map (W q)
instance (q : Param) : IsProbabilityMeasure (WLaw q) :=
  (Measure.isProbabilityMeasure_map_iff (W_meas q).aemeasurable).mpr inferInstance

theorem scaled_power (q : Param) (j : ℕ) : Tendsto
    (fun n => ∫ ω, scaled q n ω ^ j ∂law q) atTop (𝓝 (coeff q j / Real.Gamma (1+q.a*j))) := by
  have ha := a_pos q
  refine ((raw_leading q j).limit (by positivity)).congr (fun n => ?_)
  simp only [scaled,div_pow,integral_div,Real.rpow_mul_natCast (Nat.cast_nonneg n),raw,E]

theorem moments (q : Param) (j : ℕ) :
    Integrable (fun x => x^j) (WLaw q) ∧
    m q j = Real.Gamma (1+q.a*j) / j.factorial * (∫ x, x^j ∂WLaw q) := by
  have h2 := scaled_power q (j*2)
  simp only [pow_mul] at h2
  have h := moment_transfer (μ := law q) (X := fun n ω => scaled q n ω^j)
    (fun n => int_pos q n (fun x => (x / (n:ℝ)^q.a)^j))
    (fun n => int_pos q n (fun x => ((x / (n:ℝ)^q.a)^j)^2))
    ((W_meas q).pow_const j) ((scaled_ae q).mono fun ω hw => hw.pow j) (scaled_power q j) h2
  unfold WLaw
  rw [integrable_map_measure (by fun_prop) (W_meas q).aemeasurable,
    integral_map (W_meas q).aemeasurable (by fun_prop),h.2]
  refine ⟨h.1,?_⟩
  have ha := a_pos q
  have hg := Real.Gamma_pos_of_pos (show 0 < 1+q.a*j by positivity)
  unfold m
  field_simp
end ElephantWalk
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal
namespace ElephantWalk

abbrev Sample := (ℕ → ℝ) × Path

def joint (q : Param) (U : Measure ℝ) [IsProbabilityMeasure U] : Measure Sample :=
  (Measure.infinitePi (fun _ : ℕ => U)).prod (law q)

instance (q : Param) (U : Measure ℝ) [IsProbabilityMeasure U] :
    IsProbabilityMeasure (joint q U) := by unfold joint; infer_instance

def xi (n : ℕ) (ω : Sample) := ω.1 n
def draw (n : ℕ) (ω : Sample) := ω.2 n
def limit (q : Param) (ω : Sample) := xi 0 ω * W q ω.2
def X (n : ℕ) (ω : Sample) := xi 0 ω * step ω.2 n
def T (n : ℕ) (ω : Sample) := ∑ i ∈ range n, X i ω

@[fun_prop] theorem X_meas (n : ℕ) : Measurable (X n) := by
  have he : (fun ω => step ω n) = (fun x => step (past n x) n) ∘ hist n :=
    funext fun ω => (step_past ω n n le_rfl).symm
  have hm : Measurable (fun ω => step ω n) := by
    rw [he]
    exact (measurable_of_countable _).comp (hist_meas n)
  exact ((measurable_pi_apply 0).comp measurable_fst).mul (hm.comp measurable_snd)

@[fun_prop] theorem T_meas (n : ℕ) : Measurable (T n) := by unfold T; fun_prop

theorem X_first (ω : Sample) : X 0 ω = xi 0 ω := by simp [X,step]

theorem X_next (n : ℕ) (ω : Sample) :
    X (n+1) ω = if (draw n ω).2 then X (draw n ω).1.val ω else -X (draw n ω).1.val ω := by
  unfold X draw
  rw [step]
  cases h : (ω.2 n).2 <;> simp [sign]

theorem coupling (n : ℕ) (ω : Sample) :
    T n ω = xi 0 ω * ∑ i ∈ range n, step ω.2 i := by simp [T,X,mul_sum]

theorem centered (q : Param) (μ : ℝ) (n : ℕ) (ω : Sample) :
    (T n ω - n*((1-(1:ℝ))*μ/(1-q.a))) / (n:ℝ)^q.a = T n ω / (n:ℝ)^q.a := by simp

theorem parameters (q : Param) :
    3/4 < (q.p:ℝ) ∧ (q.p:ℝ) < 1 ∧ (2*(q.p:ℝ)-1)*1 = q.a := by
  simp only [Param.p]
  constructor
  · linarith [q.lower]
  constructor
  · linarith [q.upper]
  ring

variable (q : Param) (U : Measure ℝ) [IsProbabilityMeasure U]

theorem xi_law (n : ℕ) : HasLaw (xi n) U (joint q U) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => U) n).hasLaw.comp measurePreserving_fst.hasLaw

theorem draw_law (n : ℕ) : HasLaw (draw n) (drawLaw q n) (joint q U) :=
  (measurePreserving_eval_infinitePi (drawLaw q) n).hasLaw.comp measurePreserving_snd.hasLaw

theorem parent_mass (n : ℕ) (i : Fin (n+1)) :
    (parentLaw n).real {i} = (n+1:ℝ)⁻¹ := by
  simp [measureReal_def,parentLaw,Measure.uniformOfFinset_apply_singleton, ENNReal.toReal_add]

theorem sign_mass : (bernoulliMeasure true false q.p).real {true} = (q.p : ℝ) ∧
    (bernoulliMeasure true false q.p).real {false} = 1-(q.p:ℝ) := by
  simp

theorem iid : iIndepFun xi (joint q U) := by
  apply (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ℕ => U)
    (xi_law q U) (show Measurable (fun ω i => xi i ω) from measurable_fst).aemeasurable).mpr
  exact measurePreserving_fst.hasLaw

theorem draws : iIndepFun draw (joint q U) := by
  apply (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := drawLaw q)
    (draw_law q U) (show Measurable (fun ω i => draw i ω) from measurable_snd).aemeasurable).mpr
  exact measurePreserving_snd.hasLaw

theorem independent : IndepFun (fun ω i => xi i ω) (fun ω n => draw n ω) (joint q U) :=
  indepFun_prod measurable_id measurable_id

theorem independent_W : IndepFun (xi 0) (fun ω => W q ω.2) (joint q U) :=
  indepFun_prod (measurable_pi_apply 0) (W_meas q)

theorem W_law : HasLaw (fun ω => W q ω.2) (WLaw q) (joint q U) :=
  (show HasLaw (W q) (WLaw q) (law q) from ⟨(W_meas q).aemeasurable,rfl⟩).comp
    measurePreserving_snd.hasLaw

theorem walk_limit :
    ∀ᵐ ω ∂joint q U, Tendsto (fun n : ℕ => T n ω / (n:ℝ)^q.a) atTop (𝓝 (limit q ω)) := by
  have h : MeasurePreserving Prod.snd (joint q U) (law q) := measurePreserving_snd
  filter_upwards [h.quasiMeasurePreserving.tendsto_ae.eventually (position_ae q)] with ω hw
  simpa only [coupling,mul_div_assoc,limit] using hw.const_mul (xi 0 ω)

end ElephantWalk
end
