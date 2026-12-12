import ElephantInterpolationDefs
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Real Set
noncomputable section
namespace Elephant.Interpolation

namespace LinearInverse

def ker (x y : ℝ) : ℝ :=
  if x ∈ Ico (-1 : ℝ) 1 then (Icc (-1) x).indicator (fun y => (1-x)/(1-y)^2) y else 0

theorem ker_meas : Measurable (fun p : ℝ × ℝ => ker p.1 p.2) := by
  unfold ker Set.indicator
  apply Measurable.ite (measurable_fst measurableSet_Ico)
  · apply Measurable.ite (MeasurableSet.inter (measurableSet_le measurable_const measurable_snd)
      (measurableSet_le measurable_snd measurable_fst)) <;> fun_prop
  · exact measurable_const

theorem ker_nn (x y : ℝ) : 0 ≤ ker x y := by
  unfold ker
  split_ifs with hx
  · exact indicator_nonneg (fun z _ => div_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg _)) _
  · exact le_rfl

theorem ker_support (x y : ℝ) (hy : 1 < |y|) : ker x y = 0 := by
  unfold ker
  split_ifs with hx
  · exact indicator_of_notMem (fun h => hy.not_ge (abs_le.mpr ⟨h.1, h.2.trans hx.2.le⟩)) _
  · rfl

def poly (n : ℕ) (y : ℝ) := n * y^(n-1) - (n-1 : ℝ) * y^n

theorem col (n : ℕ) {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) :
    (∫ y, poly n y * ker x y) = x^n - (-1)^n * ((1-x)/2) := by
  let d := fun y : ℝ => poly n y * ((1-x)/(1-y)^2)
  have hd : ContinuousOn d (Icc (-1) x) := by
    unfold d poly
    exact (by fun_prop : ContinuousOn (fun y : ℝ => (n:ℝ) * y^(n-1) - (n-1 : ℝ) * y^n)
      (Icc (-1) x)).mul (continuousOn_const.div (by fun_prop)
        (fun y hy => pow_ne_zero _ (sub_ne_zero.mpr (hy.2.trans_lt hx.2).ne')))
  have hi : IntervalIntegrable d volume (-1) x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr hd.integrableOn_Icc
  have hderiv : ∀ y ∈ uIcc (-1) x,
      HasDerivAt (fun t : ℝ => (1-x) * (t^n / (1-t))) (d y) y := by
    rw [uIcc_of_le hx.1]
    intro y hy
    have hn : 1-y ≠ 0 := sub_ne_zero.mpr (hy.2.trans_lt hx.2).ne'
    have h := (((hasDerivAt_id' y).pow n).div
      ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id' y)) hn).const_mul (1-x)
    convert h using 1
    dsimp [d, poly]
    cases n with
    | zero => norm_num; ring
    | succ n => simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]; ring
  have he : (fun y => poly n y * ker x y) = (Icc (-1) x).indicator d := by
    ext y
    by_cases hy : y ∈ Icc (-1) x <;> simp [ker, hx, hy, d]
  rw [he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
  have hn := sub_ne_zero.mpr hx.2.ne'
  field_simp
  ring

theorem ker_int (x : ℝ) : Integrable (ker x) ∧ (∫ y, ker x y) ≤ 1 := by
  by_cases hx : x ∈ Ico (-1 : ℝ) 1
  · have he : (∫ y, ker x y) = 1 - (1-x)/2 := by simpa [poly] using col 0 hx
    constructor
    · unfold ker
      simp only [ite_true, hx]
      apply (integrable_indicator_iff measurableSet_Icc).mpr
      exact (continuousOn_const.div (by fun_prop)
        (fun y hy => pow_ne_zero _ (sub_ne_zero.mpr (hy.2.trans_lt hx.2).ne'))).integrableOn_Icc
    · rw [he]; linarith [hx.2]
  · unfold ker
    simp [hx]

def w (y : ℝ) := weight (3/4) y

theorem wm : Measurable w := by unfold w weight; fun_prop
theorem wn (y : ℝ) : 0 ≤ w y := Real.rpow_nonneg (abs_nonneg _) _

def half : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun t => t ^ (-(3/4) : ℝ))

theorem half_mass : (∫ t, half t) = 4 := by
  rw [half, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

theorem half_int : Integrable half := by
  by_contra h
  have h' := integral_undef h
  rw [half_mass] at h'
  norm_num at h'

theorem weighted_col (x : ℝ) :
    Integrable (fun y => w y * ker x y) ∧ (∫ y, w y * ker x y) ≤ 18 := by
  let m := fun y => 2 * (half y + half (-y)) + 2 * ker x y
  have km : Measurable (ker x) := ker_meas.comp (measurable_const.prodMk measurable_id)
  have mi : Integrable m :=
    ((half_int.add half_int.comp_neg).const_mul 2).add ((ker_int x).1.const_mul 2)
  have bound : (fun y => w y * ker x y) ≤ m := by
    intro y
    have hkn := ker_nn x y
    have hh : ∀ z, 0 ≤ half z := fun z =>
      indicator_nonneg (fun t ht => Real.rpow_nonneg ht.1.le _) z
    dsimp [m]
    by_cases hy : 1 < |y|
    · rw [ker_support x y hy, mul_zero]
      linarith [hh y, hh (-y)]
    have hu := le_of_not_gt hy
    by_cases hl : 1/2 ≤ |y|
    · have hw : w y ≤ 2 := by
        calc
          _ ≤ (1/2 : ℝ) ^ (-(3/4) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hl (by norm_num)
          _ ≤ (1/2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by norm_num [Real.rpow_neg_one]
      linarith [mul_le_mul_of_nonneg_right hw hkn, hh y, hh (-y)]
    have hk : ker x y ≤ 2 := by
      unfold ker Set.indicator
      split_ifs with hx hxy
      · have hyl := le_abs_self y
        have hpos : 0 < 1-y := by linarith
        apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
        nlinarith [hxy.2, mul_nonneg hpos.le (show 0 ≤ 1-2*y by linarith)]
      all_goals norm_num
    have he : w y ≤ half y + half (-y) := by
      rcases lt_trichotomy y 0 with h | h | h
      · rw [show w y = half (-y) by
              rw [half, indicator_of_mem (show -y ∈ Ioc (0:ℝ) 1 from
                ⟨neg_pos.mpr h, by simpa [abs_of_neg h] using hu⟩)]
              simp [w, weight, abs_of_neg h]]
        linarith [hh y]
      · subst y; norm_num [w, weight, Real.zero_rpow, half]
      · rw [show w y = half y by
              rw [half, indicator_of_mem (show y ∈ Ioc (0:ℝ) 1 from
                ⟨h, (le_abs_self y).trans hu⟩)]
              simp [w, weight, abs_of_pos h]]
        linarith [hh (-y)]
    linarith [mul_le_mul_of_nonneg_left hk (wn y)]
  have hi : Integrable (fun y => w y * ker x y) := by
    apply mi.mono' (wm.mul km).aestronglyMeasurable
    filter_upwards with y
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wn _) (ker_nn _ _))]
    exact bound y
  refine ⟨hi, (integral_mono hi mi bound).trans ?_⟩
  unfold m
  have his : Integrable (fun y => half y + half (-y)) := half_int.add half_int.comp_neg
  rw [integral_add (his.const_mul 2) ((ker_int x).1.const_mul 2),
    integral_const_mul, integral_const_mul, integral_add half_int half_int.comp_neg,
    integral_neg_eq_self, half_mass]
  linarith [(ker_int x).2]

theorem meas_abs {α : Type} [MeasurableSpace α] {f : α → ℝ} (hm : Measurable f) :
    Measurable (fun x => |f x|) := by
  simpa only [Real.norm_eq_abs] using hm.norm

variable {g : ℝ → ℝ}

def V (g : ℝ → ℝ) (y : ℝ) := ∫ x, ker x y * g x

theorem vm (hg : Measurable g) : Measurable (V g) :=
  (ker_meas.mul (hg.comp measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable

theorem vs (g : ℝ → ℝ) (y : ℝ) (hy : 1 < |y|) : V g y = 0 := by
  simp [V, ker_support _ _ hy]

theorem lift_int (hg : Density (3/4) g) {q : ℝ → ℝ} (hm : Measurable q)
    (hn : ∀ y, 0 ≤ q y) (hc : ∀ x, Integrable (fun y => q y * ker x y) ∧
      (∫ y, q y * ker x y) ≤ 18) :
    Integrable (fun p : ℝ × ℝ => q p.2 * ker p.1 p.2 * g p.1) (volume.prod volume) ∧
    (∫ x, ∫ y, |q y * ker x y * g x|) ≤ 18 * ∫ x, |g x| := by
  have hm' : Measurable (fun p : ℝ × ℝ => q p.2 * ker p.1 p.2 * g p.1) :=
    ((hm.comp measurable_snd).mul ker_meas).mul (hg.meas.comp measurable_fst)
  have hu (x : ℝ) : (∫ y, |q y * ker x y * g x|) ≤ 18 * |g x| := by
    simp_rw [abs_mul, abs_of_nonneg (hn _), abs_of_nonneg (ker_nn _ _)]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hc x).2 (abs_nonneg _)
  have hi : Integrable (fun x => ∫ y, |q y * ker x y * g x|) := by
    apply (hg.int.abs.const_mul 18).mono' (meas_abs hm').stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact hu x
  constructor
  · apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun x => (hc x).1.mul_const (g x)), ?_⟩
    simpa only [Real.norm_eq_abs] using hi
  · rw [← integral_const_mul]
    exact integral_mono hi (hg.int.abs.const_mul 18) hu

theorem vint (hg : Density (3/4) g) :
    Integrable (fun p : ℝ × ℝ => ker p.1 p.2 * g p.1) (volume.prod volume) := by
  have h := lift_int hg (q := fun _ => 1) measurable_const (fun _ => zero_le_one)
    (fun x => by simp only [one_mul]; exact ⟨(ker_int x).1, (ker_int x).2.trans (by norm_num)⟩)
  simpa only [one_mul] using h.1

theorem vweighted (hg : Density (3/4) g) :
    Integrable (fun y => w y * |V g y|) ∧ cost (3/4) (V g) ≤ 18 * cost (3/4) g := by
  obtain ⟨hi, hu⟩ := lift_int hg wm wn weighted_col
  have ha : (fun y => w y * |V g y|) ≤ (fun y => ∫ x, |w y * ker x y * g x|) := by
    intro y
    dsimp [V]
    have h := abs_integral_le_integral_abs (f := fun x => w y * (ker x y * g x)) (μ := volume)
    rw [integral_const_mul, abs_mul, abs_of_nonneg (wn y)] at h
    simpa only [mul_assoc] using h
  have hb : Integrable (fun y => w y * |V g y|) := by
    apply hi.abs.integral_prod_right.mono' (wm.mul (meas_abs (vm hg.meas))).aestronglyMeasurable
    filter_upwards with y
    change ‖w y * |V g y|‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wn _) (abs_nonneg _))]
    exact ha y
  refine ⟨hb, (integral_mono hb hi.abs.integral_prod_right ha).trans ?_⟩
  change (∫ y, ∫ x, |w y * ker x y * g x|) ≤ _
  rw [← integral_integral_swap (f := fun x y => |w y * ker x y * g x|) hi.abs]
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply integral_mono_ae hg.int.abs hg.weighted
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  by_cases h : 1 < |x|
  · simp [hg.support x h]
  · exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (abs_pos.mpr hx) (le_of_not_gt h) (by norm_num))

theorem vdensity (hg : Density (3/4) g) : Density (3/4) (V g) :=
  ⟨vm hg.meas, vs g, (vint hg).integral_prod_right, (vweighted hg).1⟩

def S (g : ℝ → ℝ) (y : ℝ) := g y - 2 * V g y

theorem ssmall {K : ℝ} (hg : Density (3/4) g) (hk : cost (3/4) g ≤ K) :
    Small (100 * K) (moment (S g)) := by
  have hv := vdensity hg
  have hi := hg.weighted.add (hv.weighted.const_mul 2)
  have sm : Measurable (S g) := hg.meas.sub (measurable_const.mul hv.meas)
  have hbound : (fun y => w y * |S g y|) ≤
      fun y => w y * |g y| + 2 * (w y * |V g y|) := by
    intro y
    dsimp [S]
    have h := abs_sub (g y) (2 * V g y)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith [mul_le_mul_of_nonneg_left h (wn y)]
  have hw : Integrable (fun y => w y * |S g y|) := by
    apply hi.mono' (wm.mul (meas_abs sm)).aestronglyMeasurable
    filter_upwards with y
    change ‖w y * |S g y|‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wn _) (abs_nonneg _))]
    exact hbound y
  refine ⟨S g, ⟨sm, fun y hy => by simp [S, hg.support y hy, hv.support y hy],
    hg.int.sub (hv.int.const_mul 2), hw⟩, (integral_mono hw hi hbound).trans ?_, rfl⟩
  simp only [Pi.add_apply]
  rw [integral_add hg.weighted (hv.weighted.const_mul 2), integral_const_mul]
  have hn : 0 ≤ cost (3/4) g := integral_nonneg fun y => mul_nonneg (wn y) (abs_nonneg _)
  change cost (3/4) g + 2 * cost (3/4) (V g) ≤ _
  linarith [(vweighted hg).2]

theorem mint (hg : Density (3/4) g) (n : ℕ) : Integrable (fun y => y^n * g y) := by
  apply hg.int.mono (((measurable_id'.pow_const n).mul hg.meas).aestronglyMeasurable)
  filter_upwards with y
  change ‖y^n * g y‖ ≤ _
  by_cases h : 1 < |y|
  · simp [hg.support y h]
  · rw [norm_mul, Real.norm_eq_abs, abs_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (le_of_not_gt h))

theorem pmoment (hg : Density (3/4) g) (n : ℕ) :
    (∫ y, poly n y * g y) = n * moment g (n-1) - (n-1 : ℝ) * moment g n := by
  unfold poly moment
  simp_rw [sub_mul ((n:ℝ) * _) ((n-1:ℝ) * _), mul_assoc]
  rw [integral_sub ((mint hg _).const_mul _) ((mint hg _).const_mul _),
    integral_const_mul, integral_const_mul]

theorem pprod (hg : Density (3/4) g) (n : ℕ) :
    Integrable (fun p : ℝ × ℝ => poly n p.2 * (ker p.1 p.2 * g p.1)) (volume.prod volume) := by
  have aux (m : ℕ) : Integrable (fun p : ℝ × ℝ => p.2^m * (ker p.1 p.2 * g p.1))
      (volume.prod volume) := by
    apply (vint hg).mono
    · have hm := hg.meas
      exact ((measurable_snd.pow_const m).mul (ker_meas.mul (hm.comp measurable_fst))).aestronglyMeasurable
    filter_upwards with p
    by_cases h : 1 < |p.2|
    · simp [ker_support _ _ h]
    · rw [norm_mul, Real.norm_eq_abs, abs_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (le_of_not_gt h))
  unfold poly
  simp_rw [sub_mul ((n:ℝ) * _) ((n-1:ℝ) * _), mul_assoc]
  exact ((aux (n-1)).const_mul _).sub ((aux n).const_mul _)

theorem recV (hg : Density (3/4) g) (n : ℕ) :
    n * moment (V g) (n-1) - (n-1 : ℝ) * moment (V g) n =
      moment g n - (-1)^n * ((moment g 0 - moment g 1)/2) := by
  rw [← pmoment (vdensity hg)]
  unfold V
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap (f := fun x y => poly n y * (ker x y * g x)) (pprod hg n)]
  have he : (∫ x, ∫ y, poly n y * (ker x y * g x)) =
      ∫ x, (x^n * g x - ((-1)^n / 2) * (x^0 * g x - x^1 * g x)) := by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (1:ℝ)] with x hx
    by_cases hu : 1 < |x|
    · simp [hg.support _ hu]
    have hx' := abs_le.mp (le_of_not_gt hu)
    simp_rw [← mul_assoc (poly n _) (ker x _) (g x)]
    rw [integral_mul_const, col n (show x ∈ Ico (-1 : ℝ) 1 from
      ⟨hx'.1, hx'.2.lt_of_ne hx⟩)]
    ring
  have hd : Integrable (fun x => x^0 * g x - x^1 * g x) := (mint hg 0).sub (mint hg 1)
  rw [he, integral_sub (mint hg n) (hd.const_mul _),
    integral_const_mul, integral_sub (mint hg 0) (mint hg 1)]
  unfold moment
  ring

theorem smoment (hg : Density (3/4) g) (n : ℕ) :
    moment (S g) n = moment g n - 2 * moment (V g) n := by
  unfold moment S
  simp_rw [mul_sub, mul_left_comm _ (2:ℝ) (V g _)]
  rw [integral_sub (mint hg n) ((mint (vdensity hg) n).const_mul 2), integral_const_mul]

theorem partial_sums (hg : Density (3/4) g) (n : ℕ) :
    ((n:ℝ)+1) * moment (S g) n - 2 * ∑ i ∈ Finset.range (n+1), moment (S g) i =
    ((n:ℝ)+1) * moment g n + (moment g 1 - moment g 0) *
      ∑ i ∈ Finset.range (n+1), (-1:ℝ)^i := by
  induction n with
  | zero =>
    have h := recV hg 0
    norm_num at h ⊢
    rw [smoment hg]
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => (-1:ℝ)^i)]
    have h := recV hg (n+1)
    simp only [Nat.succ_sub_one, Nat.cast_succ] at h ⊢
    rw [smoment hg n] at ih
    rw [smoment hg (n+1)]
    linear_combination ih + 2 * h

theorem solved (hg : Density (3/4) g) : Solves (moment g) (moment (S g)) := by
  refine ⟨moment g 1 - moment g 0, fun n => ?_⟩
  have href : (∑ i ∈ Finset.range (n+1), moment (S g) (n-i)) =
      ∑ i ∈ Finset.range (n+1), moment (S g) i :=
    Finset.sum_range_reflect (moment (S g)) (n+1)
  simp only [mix, atom, one_pow, one_mul, mul_one, href]
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination partial_sums hg n

end LinearInverse

theorem Small.linear_inverse {K : ℝ} {G : SeqR} (hG : Small K G) :
    ∃ F : SeqR, Small (100 * K) F ∧ Solves G F := by
  obtain ⟨g, hg, hk, rfl⟩ := hG
  exact ⟨_, LinearInverse.ssmall hg hk, LinearInverse.solved hg⟩

end Elephant.Interpolation
