import ElephantLog

open MeasureTheory Real Set Elephant.Inversion Filter
noncomputable section
namespace Elephant.Interpolation.Lift

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  {H : α → ℝ} {D : α → ℝ → ℝ} {b : ℝ}

omit [SFinite μ] in
theorem joint (hm : Measurable (Function.uncurry D)) (hi : Integrable H μ)
    (hd : ∀ᵐ p ∂μ, Integrable (D p) ∧ (∫ y, |D p y|) ≤ H p) :
    Integrable (Function.uncurry D) (μ.prod volume) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hd.mono (fun _ h => h.1), ?_⟩
  refine hi.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [hd] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hp.2

theorem monomial_bound {w : ℝ → ℝ} (hb : 0 ≤ b) (hw : Density b w) (n : ℕ) :
    (∫ y, |y^n * w y|) ≤ cost b w := by
  apply integral_mono_ae (density_pow_int hw n).abs hw.weighted
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  by_cases h : 1 < |y|
  · simp [hw.support y h]
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_one₀ (abs_nonneg _) (le_of_not_gt h)).trans
    (one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr hy) (le_of_not_gt h)
      (neg_nonpos.mpr hb))) (abs_nonneg _)

theorem collapse (hb : 0 ≤ b) (hm : Measurable (Function.uncurry D)) (hi : Integrable H μ)
    (hd : ∀ᵐ p ∂μ, Density b (D p) ∧ cost b (D p) ≤ H p) :
    ∃ w, Density b w ∧ cost b w ≤ (∫ p, H p ∂μ) ∧
      ∀ n, moment w n = ∫ p, moment (D p) n ∂μ := by
  let w := fun y => ∫ p, D p y ∂μ
  have hw : Measurable w := hm.stronglyMeasurable.integral_prod_left.measurable
  have ws : ∀ y, 1 < |y| → w y = 0 := by
    intro y hy
    exact (integral_congr_ae (hd.mono fun p h => h.1.support y hy)).trans (integral_zero _ _)
  have hpow (n : ℕ) : Integrable (fun q : α × ℝ => q.2^n * D q.1 q.2) (μ.prod volume) := by
    apply joint (D := fun p y => y^n * D p y) ((measurable_snd.pow_const n).mul hm) hi
    exact hd.mono fun p h => ⟨density_pow_int h.1 n, (monomial_bound hb h.1 n).trans h.2⟩
  have wi : Integrable w := by
    simpa only [pow_zero, one_mul, w] using (hpow 0).integral_prod_right
  have mw : Measurable (weight b) := by unfold weight; fun_prop
  let Z := fun p y => weight b y * |D p y|
  have iz : Integrable (Function.uncurry Z) (μ.prod volume) := by
    apply joint ((mw.comp measurable_snd).mul hm.norm) hi
    filter_upwards [hd] with p hp
    refine ⟨hp.1.weighted, ?_⟩
    simpa only [Z, abs_of_nonneg (mul_nonneg (wt_pos b _) (abs_nonneg _)), cost] using hp.2
  have dom (y : ℝ) : weight b y * |w y| ≤ ∫ p, Z p y ∂μ := by
    unfold Z
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (wt_pos _ _)
  have ww : Integrable (fun y => weight b y * |w y|) := by
    refine iz.integral_prod_right.mono' (mw.mul hw.norm).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_pos b _) (abs_nonneg _))]
    exact dom y
  refine ⟨w, ⟨hw, ws, wi, ww⟩, ?_, ?_⟩
  · refine (integral_mono ww iz.integral_prod_right dom).trans ?_
    rw [← integral_prod_symm _ iz, integral_prod _ iz]
    exact integral_mono_ae iz.integral_prod_left hi (hd.mono fun _ h => h.2)
  · intro n
    rw [moment, show (fun y => y^n * w y) = fun y => ∫ p, y^n * D p y ∂μ by
      ext y; rw [integral_const_mul], ← integral_prod_symm _ (hpow n),
      integral_prod _ (hpow n)]
    rfl

end Elephant.Interpolation.Lift
namespace Elephant.Interpolation.Lift

variable {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {f g : ℝ → ℝ}
  {K L : ℝ} {F G : SeqR}

def bill (f : ℝ → ℝ) (x : ℝ) := weight (3/4) x * |f x|

theorem bill_nn (f : ℝ → ℝ) (x : ℝ) : 0 ≤ bill f x :=
  mul_nonneg (wt_pos _ _) (abs_nonneg _)

structure Input (μ : Measure ℝ) (f : ℝ → ℝ) (K : ℝ) (F : SeqR) : Prop where
  meas : Measurable f
  int : Integrable f μ
  supp : ∀ᵐ x ∂μ, f x ≠ 0 → |x| ≤ 1
  nz : ∀ᵐ x ∂μ, x ≠ 0
  finite : Integrable (bill f) μ
  bound : (∫ x, bill f x ∂μ) ≤ K
  moments : ∀ n, (∫ x, x^n * f x ∂μ) = F n

theorem input_small (h : Small K F) : ∃ f, Input volume f K F := by
  obtain ⟨f,hf,hk,rfl⟩ := h
  exact ⟨f,hf.meas,hf.int,ae_of_all _ fun x hx => le_of_not_gt fun ht => hx (hf.support _ ht),
    volume.ae_ne _, hf.weighted, hk, fun _ => rfl⟩

theorem input_atom {a : ℝ} (ha : |a| = 1) :
    Input (Measure.dirac a) (fun _ => 1) 1 (atom a) := by
  refine ⟨measurable_const, integrable_dirac (by simp), ?_, ?_, integrable_dirac (by simp),
    ?_, ?_⟩
  · rw [ae_dirac_eq]
    exact eventually_pure.mpr fun _ => ha.le
  · rw [ae_dirac_eq]
    exact eventually_pure.mpr (fun h => by simp [h] at ha)
  · simp [integral_dirac, bill, weight, ha]
  · intro n
    simp [integral_dirac, atom]

def M (f g : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :=
  (f p.1 * g p.2) * mix (atom p.1) (atom p.2) n

theorem product_moment (hf : Input μ f K F) (hg : Input ν g L G) (n : ℕ) :
    Integrable (M f g n) (μ.prod ν) ∧ (∫ p, M f g n p ∂μ.prod ν) = mix F G n := by
  let T (i : ℕ) (p : ℝ × ℝ) := (p.1^i * f p.1) * (p.2^(n-i) * g p.2)
  have hi (i : ℕ) : Integrable (T i) (μ.prod ν) :=
    (pow_int hf.int hf.supp i).mul_prod (pow_int hg.int hg.supp (n-i))
  have he : M f g n = fun p => (∑ i ∈ Finset.range (n+1), T i p) / (n+1 : ℝ) := by
    funext p
    rw [M, mix, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold T atom
    ring
  rw [he]
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i), mix]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_prod_mul (μ := μ) (ν := ν) (fun x => x^i * f x)
    (fun z => z^(n-i) * g z)).trans (by rw [hf.moments, hg.moments])

omit [SFinite μ] in
theorem good_pairs (hf : Input μ f K F) (hg : Input ν g L G)
    (hne : ∀ᵐ x ∂μ, ∀ᵐ z ∂ν, x ≠ z) :
    ∀ᵐ p ∂μ.prod ν, f p.1 * g p.2 ≠ 0 →
      |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
  have hd : ∀ᵐ p ∂μ.prod ν, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr hne
  filter_upwards [hd, Measure.quasiMeasurePreserving_fst.ae hf.supp,
    Measure.quasiMeasurePreserving_snd.ae hg.supp, Measure.quasiMeasurePreserving_fst.ae hf.nz,
    Measure.quasiMeasurePreserving_snd.ae hg.nz] with p hz sx sz nx nz
  intro h
  exact ⟨sx (left_ne_zero_of_mul h), sz (right_ne_zero_of_mul h), nx, nz, hz⟩

end Elephant.Interpolation.Lift
