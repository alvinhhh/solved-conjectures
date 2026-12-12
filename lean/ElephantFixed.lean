import ElephantInterpolationDefs
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Elephant.Interpolation
namespace Fixed

variable {K L : ℝ} {f g : ℝ → ℝ} {F G : SeqR}

theorem wpos (x : ℝ) : 0 ≤ weight (3/4) x := Real.rpow_nonneg (abs_nonneg _) _

theorem wmeas : Measurable (weight (3/4)) := by
  unfold weight
  fun_prop

theorem mono (hf : Small K F) (h : K ≤ L) : Small L F := by
  obtain ⟨f,hf,hle,rfl⟩ := hf
  exact ⟨f,hf,hle.trans h,rfl⟩

theorem mdom (hf : Density (3/4) f) (n : ℕ) (x : ℝ) : |x^n * f x| ≤ |f x| := by
  by_cases hx : |x| ≤ 1
  · rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)
  · simp [hf.support x (not_le.mp hx)]

theorem mint (hf : Density (3/4) f) (n : ℕ) : Integrable (fun x => x^n * f x) := by
  have h := hf.meas
  exact hf.int.abs.mono' (by fun_prop) (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using mdom hf n x)

theorem add (ha : Small K F) (hb : Small L G) : Small (K+L) (F+G) := by
  obtain ⟨f,hf,hle,rfl⟩ := ha
  obtain ⟨g,hg,hge,rfl⟩ := hb
  have hmeas : Measurable (fun x => f x + g x) := hf.meas.add hg.meas
  have hdom (x : ℝ) : weight (3/4) x * |f x + g x| ≤
      weight (3/4) x * |f x| + weight (3/4) x * |g x| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (wpos _)
  have hsum := hf.weighted.add hg.weighted
  have hw : Integrable (fun x => weight (3/4) x * |f x + g x|) := by
    apply hsum.mono' (wmeas.mul (continuous_abs.measurable.comp hmeas)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wpos x) (abs_nonneg _))]
      exact hdom x
  refine ⟨fun x => f x + g x, ⟨hmeas, fun x hx => by
    simp [hf.support x hx,hg.support x hx], hf.int.add hg.int, hw⟩, ?_, ?_⟩
  · have h := integral_mono hw hsum hdom
    simp only [Pi.add_apply] at h
    rw [integral_add hf.weighted hg.weighted] at h
    exact h.trans (add_le_add hle hge)
  · funext n
    simp only [moment, Pi.add_apply, mul_add]
    rw [integral_add (mint hf n) (mint hg n)]

theorem scale (c : ℝ) (ha : Small K F) : Small (|c| * K) (c • F) := by
  obtain ⟨f,hf,hle,rfl⟩ := ha
  have heq : (fun x => weight (3/4) x * |c * f x|) =
      fun x => |c| * (weight (3/4) x * |f x|) := by
    funext x
    rw [abs_mul, mul_left_comm]
  refine ⟨fun x => c * f x, ⟨measurable_const.mul hf.meas, fun x hx => by
    simp [hf.support x hx], hf.int.const_mul c, ?_⟩, ?_, ?_⟩
  · rw [heq]
    exact hf.weighted.const_mul _
  · unfold cost
    rw [heq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  · funext n
    simp only [moment, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (_^n) c]
    rw [integral_const_mul]

theorem flip (ha : Small K F) : Small K (flipSeq F) := by
  obtain ⟨f,hf,hle,rfl⟩ := ha
  refine ⟨fun x => f (-x), ⟨hf.meas.comp measurable_neg, fun x hx =>
    hf.support (-x) (by simpa), hf.int.comp_neg, ?_⟩, ?_, ?_⟩
  · simpa only [weight, abs_neg] using hf.weighted.comp_neg
  · unfold cost at *
    have h := integral_neg_eq_self (fun x => weight (3/4) x * |f x|) volume
    simp only [weight, abs_neg] at h
    exact h.le.trans hle
  · funext n
    unfold flipSeq moment
    rw [← integral_neg_eq_self (fun x : ℝ => x^n * f (-x)) volume]
    simp only [neg_neg]
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [← mul_assoc, ← mul_pow, neg_one_mul]

theorem zero : Small 0 0 := by
  refine ⟨fun _ => 0, ⟨measurable_const, fun _ _ => rfl, integrable_zero _ _ _, ?_⟩, ?_, ?_⟩
  · simp
  · simp [cost]
  · funext n
    simp [moment]


/-- An absolute integral estimate for the series and for its weighted version. -/
theorem series_bound {g : ℕ → ℝ → ℝ} {K : ℕ → ℝ} {L : ℝ}
    (hg : ∀ i, Integrable (g i)) (hb : ∀ i, (∫ x, ‖g i x‖) ≤ K i)
    (hs : HasSum K L) : Integrable (fun x => ∑' i, g i x) ∧ (∫ x, ‖∑' i, g i x‖) ≤ L := by
  have hK (i : ℕ) : 0 ≤ K i := (integral_nonneg (fun _ => norm_nonneg _)).trans (hb i)
  have hL : 0 ≤ L := hs.nonneg hK
  have hfin : (∫⁻ x, ‖∑' i, g i x‖ₑ) ≤ ENNReal.ofReal L := by
    calc
      _ ≤ ∫⁻ x, ∑' i, ‖g i x‖ₑ := lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)
      _ = ∑' i, ∫⁻ x, ‖g i x‖ₑ :=
        lintegral_tsum (fun i => (hg i).aemeasurable.enorm)
      _ ≤ ∑' i, ENNReal.ofReal (K i) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← ofReal_integral_norm_eq_lintegral_enorm (hg i)]
        exact ENNReal.ofReal_le_ofReal (hb i)
      _ = ENNReal.ofReal L := by rw [← ENNReal.ofReal_tsum_of_nonneg hK hs.summable, hs.tsum_eq]
  have hi : Integrable (fun x => ∑' i, g i x) := by
    exact ⟨(AEMeasurable.tsum (fun i => (hg i).aemeasurable)).aestronglyMeasurable,
      lt_of_le_of_lt hfin ENNReal.ofReal_lt_top⟩
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hL).mp (by
    rw [ofReal_integral_norm_eq_lintegral_enorm hi]
    exact hfin)⟩

theorem norm_le_cost {f : ℝ → ℝ} (hf : Density (3/4) f) : (∫ x, ‖f x‖) ≤ cost (3/4) f := by
  apply integral_mono_ae hf.int.norm hf.weighted
  filter_upwards [Measure.ae_ne volume 0] with x hx
  simp only [Real.norm_eq_abs]
  by_cases h : |x| ≤ 1
  · have h1 : 1 ≤ weight (3/4) x := by
      simpa only [Real.one_rpow, weight] using
        Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hx) h (show -(3/4 : ℝ) ≤ 0 by norm_num)
    exact le_mul_of_one_le_left (abs_nonneg _) h1
  · simp [hf.support x (not_le.mp h)]

/-- Sum increments at the density level and exchange each moment with the series. -/
theorem sum_small {K : ℕ → ℝ} {D : ℕ → SeqR} {L : ℝ}
    (hd : ∀ i, Small (K i) (D i)) (hs : HasSum K L) :
    ∃ F, Small L F ∧ Tendsto (fun n => ∑ i ∈ Finset.range n, D i) atTop (𝓝 F) := by
  choose f hf hle he using hd
  let g : ℝ → ℝ := fun x => ∑' i, f i x
  have hm : Measurable g := Measurable.tsum (fun i => (hf i).meas)
  have hi (i) := (norm_le_cost (hf i)).trans (hle i)
  have hi' : Integrable g := (series_bound (fun i => (hf i).int) hi hs).1
  let w : ℕ → ℝ → ℝ := fun i x => weight (3/4) x * f i x
  have hw (i) : (fun x => ‖w i x‖) = fun x => weight (3/4) x * |f i x| := by
    funext x
    unfold w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wpos x)]
  have hwi (i) : Integrable (w i) := by
    have hiw := (hf i).weighted
    rw [← hw i] at hiw
    exact (integrable_norm_iff (wmeas.mul (hf i).meas).aestronglyMeasurable).mp hiw
  have hwle (i) : (∫ x, ‖w i x‖) ≤ K i := by rw [hw i]; exact hle i
  obtain ⟨hwi',hwle'⟩ := series_bound hwi hwle hs
  have hgw : (fun x => ‖∑' i, w i x‖) = fun x => weight (3/4) x * |g x| := by
    funext x
    unfold w g
    rw [tsum_mul_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg (wpos x)]
  refine ⟨moment g, ⟨g, ⟨hm, ?_, hi', ?_⟩, ?_, rfl⟩, ?_⟩
  · intro x hx
    simp [g, fun i => (hf i).support x hx]
  · rw [← hgw]
    exact hwi'.norm
  · unfold cost
    rw [← hgw]
    exact hwle'
  · apply tendsto_pi_nhds.mpr
    intro m
    have hiM (i) : (∫ x, ‖x^m * f i x‖) ≤ K i := by
      apply le_trans _ (hi i)
      exact integral_mono (mint (hf i) m).norm (hf i).int.norm
        (fun x => by simpa only [Real.norm_eq_abs] using mdom (hf i) m x)
    have hM := hasSum_integral_of_summable_integral_norm (fun i => mint (hf i) m)
      (Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) hiM hs.summable)
    simp only [tsum_mul_left] at hM
    simp only [Finset.sum_apply, ← he, moment, g]
    exact hM.tendsto_sum_nat


variable {b : ℝ} {D H : SeqR}

theorem left (F D G : SeqR) : mix (F+D) G = mix F G + mix D G := by
  funext n
  simp only [mix, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

theorem right (F G D : SeqR) : mix F (G+D) = mix F G + mix F D := by
  funext n
  simp only [mix, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

theorem flip_add (F D : SeqR) : flipSeq (F+D) = flipSeq F + flipSeq D := by
  funext n
  simp [flipSeq, mul_add]

theorem zero_rhs (b : ℝ) :
    rhs b 0 = (b * base b) • (base b • mix (atom (-1)) (atom 1)) +
      (-(2*b)) • (base b • mix (atom 0) (atom 1)) := by
  have hz (F : SeqR) : mix F 0 = 0 := by funext n; simp [mix]
  have hf : flipSeq 0 = 0 := by funext n; simp [flipSeq]
  have ht : mix (atom 0) (total b 0) = base b • mix (atom 0) (atom 1) := by
    funext n
    simp only [mix, total, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul, atom,
      one_pow, mul_one, ← Finset.sum_mul, ← mul_div_assoc]
    ring
  simp [rhs, hz, hf, ht, sub_eq_add_neg]

theorem diff_rhs (b : ℝ) (F D : SeqR) :
    rhs b (F+D) - rhs b F =
    (1+b) • (mix D (F+D) + mix F D) +
    b • (mix (flipSeq D) (F+D) + mix (flipSeq F) D) +
    (b*base b) • (mix (atom (-1)) D + mix (atom 1) (flipSeq D)) +
    (-(2*b)) • mix (atom 0) D := by
  have ht : total b (F+D) = total b F + D := by
    funext n
    simp [total, add_assoc]
  simp only [rhs, ht, flip_add, left, right, smul_add, neg_smul]
  abel

theorem solve_add (h : Solves G F) (hd : Solves (H-G) D) : Solves H (F+D) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,hd⟩ := hd
  use k+l
  intro n
  rw [right, Pi.add_apply, Pi.add_apply]
  specialize hd n
  rw [Pi.sub_apply] at hd
  linarith only [h n, hd]

/-- The remaining budget before adding increment n is twice its allowance. -/
def fee (b : ℝ) (n : ℕ) : ℝ := 50000*b*(1/2)^n

theorem fee_nonneg (hb : 0 < b) (n) : 0 ≤ fee b n := by unfold fee; positivity

theorem fee_succ (b : ℝ) (n) : fee b (n+1) = fee b n/2 := by
  unfold fee
  rw [pow_succ]
  ring

theorem fee_sum (b : ℝ) : HasSum (fee b) (100000*b) := by
  have h := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left (50000*b)
  rw [show 50000*b*(1-1/2)⁻¹ = 100000*b by ring] at h
  exact h

structure Step (b : ℝ) (n : ℕ) where
  cur : SeqR
  inc : SeqR
  bound : Small (100000*b - 2*fee b n) cur
  small : Small (fee b n) inc
  solves : Solves (rhs b cur) (cur+inc)

theorem init
    (hop : Small 8 (mix (atom (-1)) (atom 1)))
    (h01 : Small 4 (mix (atom 0) (atom 1)))
    (hinv : ∀ {K : ℝ} {G : SeqR}, Small K G → ∃ F, Small (100*K) F ∧ Solves G F)
    (hb : 0 < b) : ∃ s : Step b 0, s.cur = 0 := by
  have hbase : 0 ≤ base b := by unfold base; positivity
  have hbase' : base b ≤ 1 := by
    unfold base
    exact div_le_self zero_le_one (by linarith)
  have ha := add (scale (b * base b) (scale (base b) hop))
    (scale (-(2*b)) (scale (base b) h01))
  rw [← zero_rhs, abs_neg, abs_of_nonneg hbase, abs_of_nonneg (mul_nonneg hb.le hbase),
    abs_of_nonneg (show 0 ≤ 2*b by positivity)] at ha
  obtain ⟨F,hF,hsol⟩ := hinv ha
  refine ⟨⟨0,F,mono zero ?_,mono hF ?_, by simpa only [zero_add] using hsol⟩, rfl⟩
  · simp only [fee,pow_zero]
    linarith
  · simp only [fee,pow_zero]
    calc
      _ ≤ 100 * (b * 1 * (1*8) + 2*b * (1*4)) := by gcongr
      _ ≤ _ := by linarith

/-- Lift the change in the right hand side, without requiring a unique lift. -/
theorem advance
    (hmm : ∀ {K L : ℝ} {F G : SeqR}, Small K F → Small L G → Small (8*K*L) (mix F G))
    (h1 : ∀ {K : ℝ} {F : SeqR}, Small K F → Small (8*K) (mix (atom 1) F))
    (hm1 : ∀ {K : ℝ} {F : SeqR}, Small K F → Small (8*K) (mix (atom (-1)) F))
    (h0 : ∀ {K : ℝ} {F : SeqR}, Small K F → Small (4*K) (mix (atom 0) F))
    (hinv : ∀ {K : ℝ} {G : SeqR}, Small K G → ∃ F, Small (100*K) F ∧ Solves G F)
    (hb : 0 < b) (hb' : b < 1 / 10000000000) {n : ℕ} (s : Step b n) :
    ∃ t : Step b (n+1), t.cur = s.cur+s.inc := by
  have hbase : 0 ≤ base b := by unfold base; positivity
  have hbase' : base b ≤ 1 := by
    unfold base
    exact div_le_self zero_le_one (by linarith)
  have hfee := fee_nonneg hb n
  have hcur : Small (100000*b) s.cur := mono s.bound (by linarith)
  have hsum : Small (100000*b - 2*fee b (n+1)) (s.cur+s.inc) :=
    mono (add s.bound s.small) (by rw [fee_succ]; linarith)
  have hnew : Small (100000*b) (s.cur+s.inc) :=
    mono hsum (by linarith [fee_nonneg hb (n+1)])
  have ha := add (add (add
    (scale (1+b) (add (hmm s.small hnew) (hmm hcur s.small)))
    (scale b (add (hmm (flip s.small) hnew) (hmm (flip hcur) s.small))))
    (scale (b*base b) (add (hm1 s.small) (h1 (flip s.small)))))
    (scale (-(2*b)) (h0 s.small))
  rw [← diff_rhs, abs_neg, abs_of_nonneg (show 0 ≤ 1+b by positivity), abs_of_pos hb,
    abs_of_nonneg (mul_nonneg hb.le hbase), abs_of_nonneg (show 0 ≤ 2*b by positivity)] at ha
  obtain ⟨D,hD,hsol⟩ := hinv ha
  refine ⟨⟨s.cur+s.inc,D,hsum,mono hD ?_,solve_add s.solves hsol⟩,rfl⟩
  have hb1 : b ≤ 1 := by linarith
  have hb2 : 1+b ≤ 2 := by linarith
  rw [fee_succ]
  calc
    _ ≤ 100 * (2 * (8*fee b n*(100000*b) + 8*(100000*b)*fee b n) +
        1 * (8*fee b n*(100000*b) + 8*(100000*b)*fee b n) +
        b*1*(8*fee b n + 8*fee b n) + 2*b*(4*fee b n)) := by gcongr
    _ = 480002400*b*fee b n := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hb'.le hfee, hfee]


theorem mix_cont : Continuous (fun p : SeqR × SeqR => mix p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold mix
  exact (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_fst).mul
      ((continuous_apply (i-j)).comp continuous_snd)).div_const _

theorem rhs_cont (b : ℝ) : Continuous (rhs b) := by
  have hflip : Continuous flipSeq := by
    apply continuous_pi
    intro n
    exact continuous_const.mul (continuous_apply n)
  have htot : Continuous (total b) := by
    apply continuous_pi
    intro n
    exact continuous_const.add (continuous_apply n)
  have hmix {f g : SeqR → SeqR} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun F => mix (f F) (g F)) := mix_cont.comp (hf.prodMk hg)
  have hscale (c : ℝ) {f : SeqR → SeqR} (hf : Continuous f) :
      Continuous (fun F => c • f F) := hf.const_smul c
  have hc (G : SeqR) : Continuous (fun _ : SeqR => G) := continuous_const
  have hid : Continuous (fun F : SeqR => F) := continuous_id
  have hq := (hscale (1+b) (hmix hid hid)).add (hscale b (hmix hflip hid))
  have ha := ((hmix (hc (atom (-1))) hid).add (hmix (hc (atom 1)) hflip)).add
    (hc (base b • mix (atom (-1)) (atom 1)))
  exact (hq.add (hscale (b*base b) ha)).sub (hscale (2*b) (hmix (hc (atom 0)) htot))

/-- The zeroth equation determines the defect coefficient continuously. -/
theorem closed_solve {F G : SeqR} {f g : ℕ → SeqR}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (h : ∀ i, Solves (g i) (f i)) : Solves G F := by
  choose k hk using h
  have hmix : Tendsto (fun i => mix (atom 1) (f i)) atTop (𝓝 (mix (atom 1) F)) :=
    (mix_cont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hf)
  have hk' : Tendsto k atTop (𝓝 (F 0 - 2 * mix (atom 1) F 0 - G 0)) := by
    have hh := ((tendsto_pi_nhds.mp hf 0).sub
      ((tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_pi_nhds.mp hmix 0))).sub (tendsto_pi_nhds.mp hg 0)
    apply hh.congr'
    exact Eventually.of_forall fun i => by
      change f i 0 - 2 * mix (atom 1) (f i) 0 - g i 0 = k i
      rw [hk i 0]
      simp [mix, atom]
  refine ⟨F 0 - 2 * mix (atom 1) F 0 - G 0, fun n => ?_⟩
  exact tendsto_nhds_unique (((tendsto_pi_nhds.mp hf n).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_pi_nhds.mp hmix n))).congr'
    (Eventually.of_forall fun i => hk i n))
    ((tendsto_pi_nhds.mp hg n).add (hk'.mul tendsto_const_nhds))

end Fixed
open Fixed

/-- The kernel bounds and linear right inverse give a solution for all small positive b. -/
theorem small_fixed_point
    (hmm : ∀ {K L : ℝ} {F G : SeqR}, Small K F → Small L G → Small (8*K*L) (mix F G))
    (h1 : ∀ {K : ℝ} {F : SeqR}, Small K F → Small (8*K) (mix (atom 1) F))
    (hm1 : ∀ {K : ℝ} {F : SeqR}, Small K F → Small (8*K) (mix (atom (-1)) F))
    (h0 : ∀ {K : ℝ} {F : SeqR}, Small K F → Small (4*K) (mix (atom 0) F))
    (hop : Small 8 (mix (atom (-1)) (atom 1)))
    (h01 : Small 4 (mix (atom 0) (atom 1)))
    (hinv : ∀ {K : ℝ} {G : SeqR}, Small K G → ∃ F, Small (100*K) F ∧ Solves G F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, 0 < b → b < δ →
      ∃ F, Small (100000*b) F ∧ Solves (rhs b F) F := by
  refine ⟨1 / 10000000000, by norm_num, ?_⟩
  intro b hb hb'
  let start := Classical.choose (init hop h01 hinv hb)
  have hnext (n : ℕ) (s : Step b n) := advance hmm h1 hm1 h0 hinv hb hb' s
  let s : (n : ℕ) → Step b n := Nat.rec start (fun n p => Classical.choose (hnext n p))
  have hrec (n : ℕ) : (s (n+1)).cur = (s n).cur + (s n).inc :=
    Classical.choose_spec (hnext n (s n))
  have hz : (s 0).cur = 0 := by
    exact Classical.choose_spec (init hop h01 hinv hb)
  have hs (n : ℕ) : (s n).cur = ∑ i ∈ Finset.range n, (s i).inc := by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [hrec, ih, Finset.sum_range_succ]
  obtain ⟨F,hF,hlim⟩ := sum_small (fun n => (s n).small) (fee_sum b)
  have ht : Tendsto (fun n => (s n).cur) atTop (𝓝 F) := by
    simp only [hs]
    exact hlim
  refine ⟨F,hF,closed_solve (ht.comp (tendsto_add_atTop_nat 1))
    (((rhs_cont b).tendsto _).comp ht) ?_⟩
  intro i
  simp only [Function.comp_apply, hrec]
  exact (s i).solves

end Elephant.Interpolation

#print axioms Elephant.Interpolation.small_fixed_point
