import ElephantUniformBasic

open Real MeasureTheory Set
noncomputable section
namespace Elephant.Interpolation.UniformBounds

variable {a b : ℝ}

theorem weight_neg (s a : ℝ) : weight s (-a) = weight s a := by simp [weight]

theorem w_one (ha : 0 < a) (ha' : a ≤ 1) : 1 ≤ weight (3/4) a := by
  rw [weight, abs_of_pos ha]
  exact one_le_rpow_of_pos_of_le_one_of_nonpos ha ha' (by norm_num)

/-- Writing positive endpoints as fourth powers reduces both estimates to polynomials. -/
def root (a : ℝ) : ℝ := a ^ (1/4 : ℝ)

theorem root_pos (ha : 0 < a) : 0 < root a := by unfold root; positivity

theorem root_sq (ha : 0 ≤ a) : root a ^ 2 = √a := by
  rw [root, ← Real.rpow_mul_natCast ha, Real.sqrt_eq_rpow]
  norm_num

theorem root_four (ha : 0 ≤ a) : root a ^ 4 = a := by
  rw [root, ← Real.rpow_mul_natCast ha]
  norm_num

theorem w_root (ha : 0 ≤ a) : weight (3/4) a = (root a ^ 3)⁻¹ := by
  rw [weight, abs_of_nonneg ha, Real.rpow_neg ha, root, ← Real.rpow_mul_natCast ha]
  norm_num

theorem root_mul (ha : 0 < a) : root a = a * weight (3/4) a := by
  rw [w_root ha.le]
  rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero 3 (root_pos ha).ne')]
  linear_combination root_four ha.le

theorem same_sign (ha : 0 < a) (hb : 0 < b) :
    2 / (√a * √b * (√a + √b)) ≤ 4 * weight (3/4) a * weight (3/4) b := by
  rw [w_root ha.le, w_root hb.le, ← root_sq ha.le, ← root_sq hb.le]
  have hp := root_pos ha
  have hq := root_pos hb
  field_simp
  nlinarith [sq_nonneg (root a - root b)]

theorem opposite (ha : 0 < a) (hb : 0 < b) :
    2 * (1 / √a + 1 / √b) / (a + b) ≤ 4 * weight (3/4) a * weight (3/4) b := by
  rw [w_root ha.le, w_root hb.le, ← root_sq ha.le, ← root_sq hb.le]
  have hp := root_pos ha
  have hq := root_pos hb
  have hm := mul_le_mul_of_nonneg_right
    (show 2 * root a * root b ≤ root a ^ 2 + root b ^ 2 by nlinarith [sq_nonneg (root a - root b)])
    (show 0 ≤ root a ^ 2 + root b ^ 2 by positivity)
  field_simp
  nlinarith only [hm, sq_nonneg (root a ^ 2 - root b ^ 2), root_four ha.le,
    root_four hb.le, ha, hb]

theorem at_zero (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    (a+b)⁻¹ ≤ weight (3/4) a * weight (3/4) b := by
  rw [w_root ha.le, w_root hb.le, ← mul_inv]
  have hp := root_pos ha
  have hq := root_pos hb
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have hle : root a * root b ≤ 1 :=
    (mul_le_of_le_one_left hq.le (show root a ≤ 1 from
      Real.rpow_le_one ha.le ha' (by norm_num : (0:ℝ) ≤ 1/4))).trans
        (Real.rpow_le_one hb.le hb' (by norm_num : (0:ℝ) ≤ 1/4))
  rw [← mul_pow]
  refine (pow_le_pow_of_le_one (by positivity) hle (by decide : 2 ≤ 3)).trans ?_
  nlinarith only [sq_nonneg (root a ^ 2 - root b ^ 2), root_four ha.le,
    root_four hb.le, ha, hb]

/-- Include integrability so a cost formula cannot hold just by the Bochner integral convention. -/
def Mass (f : ℝ → ℝ) (m : ℝ) : Prop := Integrable f ∧ (∫ y, f y) = m

variable {f g : ℝ → ℝ} {m n s : ℝ}

theorem Mass.scale (hf : Mass f m) (r : ℝ) : Mass (fun y => f y * r) (m * r) :=
  ⟨hf.1.mul_const r, by rw [integral_mul_const, hf.2]⟩

theorem Mass.add (hf : Mass f m) (hg : Mass g n) :
    Mass (fun y => f y + g y) (m+n) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem Mass.reflect (hf : Mass f m) : Mass (fun y => f (-y)) m :=
  by
    let : Measure.IsNegInvariant (volume : Measure ℝ) := by
      constructor
      rw [Measure.neg_def]
      simpa using Real.map_volume_mul_left (a := -1) (by norm_num)
    exact ⟨hf.1.comp_neg, by rw [integral_neg_eq_self, hf.2]⟩

theorem Mass.congr (hf : Mass f m) (h : f =ᵐ[volume] g) : Mass g m :=
  ⟨hf.1.congr h, (integral_congr_ae h).symm.trans hf.2⟩

def wm (s : ℝ) (f : ℝ → ℝ) (y : ℝ) := weight s y * |f y|

theorem Mass.cost_eq (h : Mass (wm s f) m) : cost s f = m := h.2

theorem Mass.wreflect (hf : Mass (wm s f) m) (hg : ∀ y, g (-y) = f y) :
    Mass (wm s g) m := by
  apply hf.reflect.congr
  filter_upwards with y
  simpa only [wm, weight_neg, neg_neg] using
    (congrArg (fun t => weight s y * |t|) (hg (-y))).symm

theorem piece (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : -1 < -s ∨ -s ≠ -1 ∧ 0 < a) :
    Mass ((Ioo a b).indicator (weight s))
      ((b ^ (-s + 1) - a ^ (-s + 1)) / (-s + 1)) := by
  have hr : -1 < -s ∨ -s ≠ -1 ∧ 0 ∉ uIcc a b :=
    hs.imp_right fun h => ⟨h.1, by rw [uIcc_of_le hab]; exact fun ht => h.2.not_ge ht.1⟩
  have hi : IntervalIntegrable (fun y : ℝ => y ^ (-s)) volume a b := by
    rcases hr with h | h
    · exact intervalIntegral.intervalIntegrable_rpow' h
    · exact intervalIntegral.intervalIntegrable_rpow (Or.inr h.2)
  have he : EqOn (weight s) (fun y : ℝ => y ^ (-s)) (Ioo a b) :=
    fun _ hy => by rw [weight, abs_of_pos (ha.trans_lt hy.1)]
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioo, integrableOn_congr_fun he measurableSet_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hi
  · rw [integral_indicator measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo he,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab, integral_rpow hr]

theorem piece_small (ha : 0 ≤ a) (hab : a ≤ b) :
    Mass ((Ioo a b).indicator (weight (3/4))) (4 * (root b - root a)) := by
  have h := piece (s := 3/4) ha hab (.inl (by norm_num))
  rw [show -(3/4 : ℝ)+1 = 1/4 by norm_num] at h
  unfold root
  convert h using 1
  ring

theorem piece_large (ha : 0 < a) (hab : a ≤ b) :
    Mass ((Ioo a b).indicator (weight (3/2))) (2 * (1 / √a - 1 / √b)) := by
  have h := piece (s := 3/2) ha.le hab (.inr ⟨by norm_num, ha⟩)
  rw [show -(3/2 : ℝ)+1 = -(1/2) by norm_num, Real.rpow_neg ha.le,
      Real.rpow_neg (ha.le.trans hab), ← sqrt_eq_rpow, ← sqrt_eq_rpow] at h
  convert h using 1
  ring

theorem piece_tail (ha : 0 < a) (ha' : a ≤ 1) :
    Mass ((Icc a 1).indicator (weight (3/2))) (2 * (1 / √a - 1)) := by
  have h := piece_large ha ha'
  rw [Real.sqrt_one, div_one] at h
  apply h.congr
  filter_upwards [Ioo_ae_eq_Icc (a := a) (b := (1 : ℝ)) (μ := volume)] with t ht
  by_cases he : t ∈ Ioo a 1
  · rw [indicator_of_mem he, indicator_of_mem (ht.mp he)]
  · rw [indicator_of_notMem he, indicator_of_notMem (mt ht.mpr he)]


theorem mass_U_order (s : ℝ) (h : a ≤ b) {m : ℝ}
    (H : Mass ((Ioo a b).indicator (weight s)) m) :
    Mass (wm s (U a b)) (m / (b-a)) := by
  rw [div_eq_mul_inv]
  apply (H.scale (b-a)⁻¹).congr
  filter_upwards with t
  rw [wm, abs_of_nonneg (U_nonneg _ _ _), U_order h]
  by_cases ht : t ∈ Ioo a b <;> simp [ht]

theorem mass_zero (z : ℝ) : Mass (wm (3/4) (U 0 z)) (4 * weight (3/4) z) := by
  have aux (b : ℝ) (hb : 0 ≤ b) : Mass (wm (3/4) (U 0 b)) (4 * weight (3/4) b) := by
    have h := mass_U_order _ hb (piece_small le_rfl hb)
    rcases hb.eq_or_lt with h0 | hpos
    · subst b
      simpa [weight] using h
    rw [sub_zero, show root 0 = 0 by norm_num [root], sub_zero, root_mul hpos,
      show 4 * (b * weight (3/4) b) / b = 4 * weight (3/4) b by field_simp] at h
    exact h
  rcases le_total 0 z with h | h
  · exact aux z h
  have h' := aux (-z) (neg_nonneg.mpr h)
  rw [weight_neg] at h'
  apply h'.wreflect
  intro t
  simpa [U_swap z 0] using U_reflect 0 (-z) t

theorem mass_cross (ha : 0 < a) (hb : 0 < b) :
    Mass (wm (3/4) (U (-a) b)) (4 * (root a + root b) / (a+b)) := by
  rw [show a+b = b-(-a) by ring]
  apply mass_U_order _ (by linarith)
  have h := (piece_small le_rfl ha.le).reflect.add (piece_small le_rfl hb.le)
  simp only [show root 0 = 0 by norm_num [root], sub_zero, ← mul_add] at h
  apply h.congr
  filter_upwards with t
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [indicator_of_notMem (show t ∉ Ioo 0 b from fun h => ht.not_gt h.1), add_zero]
    by_cases hl : -a < t
    · rw [indicator_of_mem (show -t ∈ Ioo 0 a from ⟨by linarith, by linarith⟩),
        indicator_of_mem (show t ∈ Ioo (-a) b from ⟨hl, ht.trans hb⟩), weight_neg]
    · rw [indicator_of_notMem (show -t ∉ Ioo 0 a from fun h => hl (by linarith [h.2])),
        indicator_of_notMem (show t ∉ Ioo (-a) b from fun h => hl h.1)]
  · subst t
    norm_num [indicator, weight, ha, hb]
  · rw [indicator_of_notMem (show -t ∉ Ioo 0 a from fun h => (neg_lt_zero.mpr ht).not_gt h.1),
      zero_add]
    by_cases hr : t < b
    · rw [indicator_of_mem (show t ∈ Ioo 0 b from ⟨ht, hr⟩),
        indicator_of_mem (show t ∈ Ioo (-a) b from ⟨by linarith, hr⟩)]
    · rw [indicator_of_notMem (show t ∉ Ioo 0 b from fun h => hr h.2),
        indicator_of_notMem (show t ∉ Ioo (-a) b from fun h => hr h.2)]

theorem at_cross (ha : 0 < a) (hb : 0 < b) : U (-a) b 0 = (a+b)⁻¹ := by
  rw [U_order (by linarith : -a ≤ b), indicator_of_mem (show 0 ∈ Ioo (-a) b from
    ⟨neg_lt_zero.mpr ha, hb⟩), sub_neg_eq_add, add_comm]

/-- When the interval crosses zero, subtraction leaves exactly the two outer tails. -/
theorem remainder_cross (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    Mass (wm (3/2) (UR (-a) b))
      ((2 * (1 / √a - 1) + 2 * (1 / √b - 1)) / (a+b)) := by
  rw [div_eq_mul_inv _ (a+b)]
  apply (((piece_tail ha ha').reflect.add (piece_tail hb hb')).scale (a+b)⁻¹).congr
  filter_upwards with t
  rw [wm, UR, at_cross ha hb, U_order (by linarith : -a ≤ b), sub_neg_eq_add, add_comm b a]
  have hc : 0 ≤ (a+b)⁻¹ := by positivity
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem ht]
    obtain ⟨ht₁, ht₂⟩ := ht
    rcases le_or_gt t (-a) with hl | hl
    · have hl' : -t ∈ Icc a 1 := ⟨by linarith, by linarith⟩
      have hr' : t ∉ Icc b 1 := fun h => (show t < b by linarith).not_ge h.1
      have hm : t ∉ Ioo (-a) b := fun h => hl.not_gt h.1
      simp only [indicator_of_mem hl', indicator_of_notMem hr', indicator_of_notMem hm,
        weight_neg, add_zero, zero_sub, abs_neg, abs_of_nonneg hc]
    have hl' : -t ∉ Icc a 1 := fun h => (show -t < a by linarith).not_ge h.1
    rw [indicator_of_notMem hl', zero_add]
    rcases lt_or_ge t b with hr | hr
    · rw [indicator_of_notMem (show t ∉ Icc b 1 from fun h => hr.not_ge h.1),
        indicator_of_mem (show t ∈ Ioo (-a) b from ⟨hl, hr⟩)]
      simp
    · rw [indicator_of_mem (show t ∈ Icc b 1 from ⟨hr, ht₂⟩),
        indicator_of_notMem (show t ∉ Ioo (-a) b from fun h => hr.not_gt h.2)]
      simp [abs_of_nonneg hc]
  · have hl : -t ∉ Icc a 1 := by
      rintro ⟨h₁,h₂⟩
      exact ht ⟨by linarith, by linarith⟩
    have hr : t ∉ Icc b 1 := by
      rintro ⟨h₁,h₂⟩
      exact ht ⟨by linarith, h₂⟩
    rw [indicator_of_notMem hl, indicator_of_notMem hr, indicator_of_notMem ht]
    simp

theorem remainder_pos (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    Mass (wm (3/2) (UR a b)) (2 / (√a * √b * (√a + √b))) := by
  have h0 : U a b 0 = 0 := by simp [U_order hab.le, indicator, ha.not_gt]
  have he : UR a b = U a b := by
    funext t
    rw [UR, h0]
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · simp [ht]
    have ht' : 1 < |t| := lt_of_not_ge (fun h => ht (abs_le.mp h))
    rw [indicator_of_notMem ht, U_support (by rw [abs_of_pos ha]; exact hab.le.trans hb)
      (by rw [abs_of_pos (ha.trans hab)]; exact hb) ht']
  rw [he]
  have hb0 := ha.trans hab
  have h := mass_U_order _ hab.le (piece_large ha hab.le)
  convert h using 1
  have hd := sub_pos.mpr hab
  field_simp
  nlinarith only [Real.sq_sqrt ha.le, Real.sq_sqrt hb0.le]

variable {x z : ℝ}

/-- Record the estimates together so endpoint swap and reflection need only one proof each. -/
structure Facts (x z : ℝ) : Prop where
  point : |U x z 0| ≤ weight (3/4) x * weight (3/4) z
  small : ∃ m, Mass (wm (3/4) (U x z)) m ∧ m ≤ 8 * weight (3/4) x * weight (3/4) z
  large : ∃ m, Mass (wm (3/2) (UR x z)) m ∧ m ≤ 4 * weight (3/4) x * weight (3/4) z ∧
    (0 < x*z → x ≠ z → m = 2 / (√|x*z| * (√|x| + √|z|))) ∧
    (x*z < 0 → m ≤ 2 * (1 / √|x| + 1 / √|z|) / (|x|+|z|))

theorem Facts.swap (h : Facts x z) : Facts z x := by
  obtain ⟨hp, ⟨m, hm, hl⟩, ⟨k, hk, hl', hs, ho⟩⟩ := h
  rw [U_swap x z] at hp hm
  rw [UR_swap x z] at hk
  refine ⟨by rw [mul_comm]; exact hp, ⟨m, hm, by rw [mul_right_comm]; exact hl⟩,
    ⟨k, hk, by rw [mul_right_comm]; exact hl', ?_, ?_⟩⟩
  · rw [mul_comm z x, add_comm (√|z|)]
    exact fun h1 h2 => hs h1 (Ne.symm h2)
  · rw [mul_comm z x, add_comm (1 / √|z|), add_comm |z|]
    exact ho

theorem Facts.reflect (h : Facts x z) : Facts (-z) (-x) := by
  obtain ⟨hp, ⟨m, hm, hl⟩, ⟨k, hk, hl', hs, ho⟩⟩ := h.swap
  have hu : ∀ t, U (-z) (-x) (-t) = U z x t := by
    intro t
    rw [U_reflect, U_swap]
  have hr : ∀ t, UR (-z) (-x) (-t) = UR z x t := by
    intro t
    rw [UR_reflect, UR_swap]
  refine ⟨?_, ⟨m, hm.wreflect hu, by rwa [weight_neg, weight_neg]⟩,
    ⟨k, hk.wreflect hr, by rwa [weight_neg, weight_neg], ?_, ?_⟩⟩
  · simpa only [neg_zero, weight_neg] using
      (show |U (-z) (-x) (-0)| ≤ weight (3/4) (-z) * weight (3/4) (-x) by
        rw [hu, weight_neg, weight_neg]; exact hp)
  · simpa only [neg_mul_neg, ne_eq, neg_inj, abs_neg] using hs
  · simpa only [neg_mul_neg, abs_neg] using ho

theorem diag (x : ℝ) : Facts x x := by
  have h1 : Mass (wm (3/4) (U x x)) 0 := by
    rw [show wm (3/4) (U x x) = fun _ => 0 by funext t; simp [wm, U_diag]]
    simp [Mass]
  have h2 : Mass (wm (3/2) (UR x x)) 0 := by
    rw [show wm (3/2) (UR x x) = fun _ => 0 by funext t; simp [wm, UR, U_diag]]
    simp [Mass]
  have hw : 0 ≤ weight (3/4) x := by unfold weight; positivity
  refine ⟨by rw [U_diag, abs_zero]; positivity, ⟨0, h1, by positivity⟩,
    ⟨0, h2, by positivity, fun _ h => (h rfl).elim, fun h => ?_⟩⟩
  exact (h.not_ge (mul_self_nonneg _)).elim

theorem positive (ha : 0 < a) (hab : a < b) (hb' : b ≤ 1) : Facts a b := by
  have hb := ha.trans hab
  have hwa := w_one ha (hab.le.trans hb')
  have hwb := w_one hb hb'
  have he := mass_U_order _ hab.le (piece_small ha.le hab.le)
  have hr := remainder_pos ha hab hb'
  refine ⟨?_, ⟨_, he, ?_⟩, ⟨_, hr, same_sign ha hb, ?_, fun h => (h.not_ge (mul_pos ha hb).le).elim⟩⟩
  · rw [U_order hab.le, indicator_of_notMem (show (0:ℝ) ∉ Ioo a b from fun h => ha.not_gt h.1),
      abs_zero]
    exact mul_nonneg (by linarith) (by linarith)
  · have hw : weight (3/4) b ≤ weight (3/4) a := by
      rw [weight, weight, abs_of_pos ha, abs_of_pos hb]
      exact Real.rpow_le_rpow_of_nonpos ha hab.le (by norm_num)
    rw [root_mul ha, root_mul hb]
    apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
    calc
      _ ≤ 4 * weight (3/4) a * (b-a) := by nlinarith only [mul_le_mul_of_nonneg_left hw hb.le]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab.le)
        nlinarith [mul_le_mul_of_nonneg_left hwb (show 0 ≤ weight (3/4) a by linarith)]
  · intro _ _
    rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos (mul_pos ha hb), Real.sqrt_mul ha.le]

theorem crossing (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1) : Facts (-a) b := by
  have hwa := w_one ha ha'
  have hwb := w_one hb hb'
  have hl : (2 * (1 / √a - 1) + 2 * (1 / √b - 1)) / (a+b) ≤
      2 * (1 / √a + 1 / √b) / (a+b) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨?_, ⟨_, mass_cross ha hb, ?_⟩,
    ⟨_, remainder_cross ha hb ha' hb', ?_, ?_, ?_⟩⟩
  · rw [abs_of_nonneg (U_nonneg _ _ _), at_cross ha hb, weight_neg]
    exact at_zero ha hb ha' hb'
  · rw [weight_neg, root_mul ha, root_mul hb]
    apply (div_le_iff₀ (by positivity : 0 < a+b)).mpr
    have ha0 : 0 ≤ a * weight (3/4) a := mul_nonneg ha.le (by linarith)
    have hb0 : 0 ≤ b * weight (3/4) b := mul_nonneg hb.le (by linarith)
    nlinarith only [ha0, hb0, mul_le_mul_of_nonneg_left hwa hb0, mul_le_mul_of_nonneg_left hwb ha0]
  · rw [weight_neg]
    exact hl.trans (opposite ha hb)
  · intro h
    exact (h.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)).elim
  · intro _
    rw [abs_neg, abs_of_pos ha, abs_of_pos hb]
    exact hl

theorem facts (hx : |x| ≤ 1) (hz : |z| ≤ 1) (h0x : x ≠ 0) (h0z : z ≠ 0) : Facts x z := by
  have pos_pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
      Facts a b := by
    rcases lt_trichotomy a b with h | h | h
    · exact positive ha h hb'
    · subst b; exact diag a
    · exact (positive hb h ha').swap
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  rcases h0x.lt_or_gt with hn | hp <;> rcases h0z.lt_or_gt with hm | hq
  · simpa only [neg_neg] using
      (pos_pair (-z) (-x) (by linarith) (by linarith) (by linarith) (by linarith)).reflect
  · simpa only [neg_neg] using crossing (neg_pos.mpr hn) hq (by linarith) hz2
  · simpa only [neg_neg] using (crossing (neg_pos.mpr hm) hp (by linarith) hx2).swap
  · exact pos_pair x z hp hq hx2 hz2

end Elephant.Interpolation.UniformBounds

namespace Elephant.Interpolation
open UniformBounds
variable {x z : ℝ}

theorem U_integrable (x z : ℝ) : Integrable (U x z) := by
  change Integrable ((Ioo (min x z) (max x z)).indicator (fun _ => |z-x|⁻¹))
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const measure_Ioo_lt_top.ne

theorem U_density (hx : |x| ≤ 1) (hz : |z| ≤ 1) : Density (3/4) (U x z) := by
  refine ⟨measurable_U measurable_const measurable_const measurable_id,
    fun _ hy => U_support hx hz hy, U_integrable _ _, ?_⟩
  by_cases h : x = 0
  · subst x; exact (mass_zero z).1
  by_cases h' : z = 0
  · subst z; rw [U_swap]; exact (mass_zero x).1
  obtain ⟨_, hm, _⟩ := (facts hx hz h h').small
  exact hm.1

theorem U_cost (hx : |x| ≤ 1) (hz : |z| ≤ 1) (h0x : x ≠ 0) (h0z : z ≠ 0) :
    cost (3/4) (U x z) ≤ 8 * weight (3/4) x * weight (3/4) z := by
  obtain ⟨_, hm, hl⟩ := (facts hx hz h0x h0z).small
  exact hm.cost_eq.le.trans hl

theorem U_cost_zero (z : ℝ) : cost (3/4) (U 0 z) = 4 * weight (3/4) z :=
  (mass_zero z).cost_eq

theorem U_at_zero (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |U x z 0| ≤ weight (3/4) x * weight (3/4) z := by
  have aux (t : ℝ) : U 0 t 0 = 0 := by
    simp only [U, indicator, mem_Ioo, min_lt_iff, lt_max_iff]
    split_ifs <;> first | rfl | exfalso; grind
  by_cases h : x = 0
  · subst x; rw [aux, abs_zero]; unfold weight; positivity
  by_cases h' : z = 0
  · subst z; rw [U_swap, aux, abs_zero]; unfold weight; positivity
  exact (facts hx hz h h').point

theorem UR_density (hx : |x| ≤ 1) (hz : |z| ≤ 1) (h0x : x ≠ 0) (h0z : z ≠ 0) :
    Density (3/2) (UR x z) := by
  obtain ⟨_, hm, _⟩ := (facts hx hz h0x h0z).large
  refine ⟨measurable_UR measurable_const measurable_const measurable_id,
    fun _ hy => UR_support _ _ hy, ?_, hm.1⟩
  change Integrable ((Icc (-1 : ℝ) 1).indicator (U x z - fun _ => U x z 0))
  rw [integrable_indicator_iff measurableSet_Icc]
  exact (U_integrable x z).integrableOn.sub
    (integrableOn_const (C := U x z 0) measure_Icc_lt_top.ne)

theorem UR_cost (hx : |x| ≤ 1) (hz : |z| ≤ 1) (h0x : x ≠ 0) (h0z : z ≠ 0) :
    cost (3/2) (UR x z) ≤ 4 * weight (3/4) x * weight (3/4) z := by
  obtain ⟨_, hm, hl, _⟩ := (facts hx hz h0x h0z).large
  exact hm.cost_eq.le.trans hl

theorem UR_same (hx : |x| ≤ 1) (hz : |z| ≤ 1) (hs : 0 < x*z) (hne : x ≠ z) :
    cost (3/2) (UR x z) = 2 / (√|x*z| * (√|x| + √|z|)) := by
  obtain ⟨h0x,h0z⟩ := mul_ne_zero_iff.mp hs.ne'
  obtain ⟨_, hm, _, he, _⟩ := (facts hx hz h0x h0z).large
  exact hm.cost_eq.trans (he hs hne)

theorem UR_opposite (hx : |x| ≤ 1) (hz : |z| ≤ 1) (hs : x*z < 0) :
    cost (3/2) (UR x z) ≤ 2 * (1 / √|x| + 1 / √|z|) / (|x|+|z|) := by
  obtain ⟨h0x,h0z⟩ := mul_ne_zero_iff.mp hs.ne
  obtain ⟨_, hm, _, _, he⟩ := (facts hx hz h0x h0z).large
  exact hm.cost_eq.le.trans (he hs)

end Elephant.Interpolation
