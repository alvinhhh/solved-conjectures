import DirectionOrder

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection
open Set

def startX : ℝ := 63297662772 / 10^10
def startY : ℝ := 909516672787 / 10^11
def stride : ℝ := 1 / 10^11

-- The scale represents the reduced argument exactly, with 27 guard digits.
private def scale : ℕ := 10^56 * 2^210
private def start (p : ℕ) : ℕ := scale + p * 10^27

-- Bias zero rounds down. Bias one gives a strict upper bound.
private def squares (a bias seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | n+1 => (squares a bias seed n)^2 / a + bias

private theorem square_bounds (a l h n : ℕ) (ha : 0 < a) (z : ℝ)
    (hl : (l : ℝ) / a ≤ Real.exp z) (hh : Real.exp z ≤ (h : ℝ) / a) :
    (squares a 0 l n : ℝ) / a ≤ Real.exp (2^n * z) ∧
    Real.exp (2^n * z) ≤ (squares a 1 h n : ℝ) / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  induction n with
  | zero => simpa [squares] using And.intro hl hh
  | succ n ih =>
    rw [show (2 : ℝ)^(n+1) * z = 2^n * z + 2^n * z by ring, Real.exp_add, ← sq]
    constructor
    · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ih.1 2)
      rw [div_pow, sq (a : ℝ), ← div_div, div_le_div_iff_of_pos_right ha', le_div_iff₀ ha']
      simp only [squares, Nat.add_zero]
      exact_mod_cast Nat.div_mul_le_self ((squares a 0 l n)^2) a
    · refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le ih.2 2) ?_
      rw [div_pow, sq (a : ℝ), ← div_div, div_le_div_iff_of_pos_right ha', div_le_iff₀ ha',
        mul_comm _ (a : ℝ)]
      rw [squares]
      exact_mod_cast (Nat.lt_mul_div_succ ((squares a 1 h n)^2) ha).le

private theorem exp_bounds (p lo hi : ℕ)
    (hz : (p : ℝ) / 10^29 / 2^210 < 1)
    (hl : (start p : ℝ) / scale ≤ (p : ℝ) / 10^29 / 2^210 + 1)
    (hh : 1 / (1 - (p : ℝ) / 10^29 / 2^210) ≤ ((start p + 1 : ℕ) : ℝ) / scale)
    (hlo : lo * scale ≤ squares scale 0 (start p) 210 * 10^47)
    (hhi : squares scale 1 (start p + 1) 210 * 10^47 ≤ hi * scale) :
    (lo : ℝ) / 10^47 ≤ Real.exp ((p : ℝ) / 10^29) ∧
    Real.exp ((p : ℝ) / 10^29) ≤ (hi : ℝ) / 10^47 := by
  let z := (p : ℝ) / 10^29 / 2^210
  have hu : Real.exp z ≤ 1 / (1 - z) := by
    rw [one_div, ← inv_inv (Real.exp z), ← Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (sub_pos.mpr hz)).mpr (Real.one_sub_le_exp_neg z)
  have hs : 0 < scale := by unfold scale; positivity
  have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
  have h := square_bounds scale (start p) (start p + 1) 210 hs z
    (hl.trans (Real.add_one_le_exp z)) (hu.trans hh)
  rw [show (2 : ℝ)^210 * z = (p : ℝ) / 10^29 from mul_div_cancel₀ _ (by positivity)] at h
  constructor
  · refine le_trans ?_ h.1
    rw [div_le_div_iff₀ (by positivity) hs']
    exact_mod_cast hlo
  · refine le_trans h.2 ?_
    rw [div_le_div_iff₀ hs' (by positivity)]
    exact_mod_cast hhi

private theorem exp_x :
    56102545408841034296954520547108252306178727884247 / 10^47 ≤ Real.exp (startX) ∧
    Real.exp (startX) ≤ 56102545408841034296954520547108252306178727884248 / 10^47 := by
  rw [show startX = 632976627720000000000000000000 / 10^29 by
    norm_num [startX]]
  simpa only [Nat.cast_ofNat] using
    exp_bounds 632976627720000000000000000000
      56102545408841034296954520547108252306178727884247
      56102545408841034296954520547108252306178727884248
      (by norm_num) (by norm_num [start, scale]) (by norm_num [start, scale])
      (by decide +kernel) (by decide +kernel)

private theorem exp_y :
    891211376867072138846602934432031597174655304517895 / 10^47 ≤ Real.exp (startY) ∧
    Real.exp (startY) ≤ 891211376867072138846602934432031597174655304517896 / 10^47 := by
  rw [show startY = 909516672787000000000000000000 / 10^29 by
    norm_num [startY]]
  simpa only [Nat.cast_ofNat] using
    exp_bounds 909516672787000000000000000000
      891211376867072138846602934432031597174655304517895
      891211376867072138846602934432031597174655304517896
      (by norm_num) (by norm_num [start, scale]) (by norm_num [start, scale])
      (by decide +kernel) (by decide +kernel)

private theorem exp_u :
    56102545409402059751045736017348248913788892963552 / 10^47 ≤ Real.exp (startX + stride) ∧
    Real.exp (startX + stride) ≤ 56102545409402059751045736017348248913788892963553 / 10^47 := by
  rw [show startX + stride = 632976627721000000000000000000 / 10^29 by
    norm_num [startX, stride]]
  simpa only [Nat.cast_ofNat] using
    exp_bounds 632976627721000000000000000000
      56102545409402059751045736017348248913788892963552
      56102545409402059751045736017348248913788892963553
      (by norm_num) (by norm_num [start, scale]) (by norm_num [start, scale])
      (by decide +kernel) (by decide +kernel)

private theorem exp_v :
    891211376962107785499084867574227677136052751018481 / 10^47 ≤ Real.exp (startY + rightBound * stride) ∧
    Real.exp (startY + rightBound * stride) ≤ 891211376962107785499084867574227677136052751018482 / 10^47 := by
  rw [show startY + rightBound * stride = 909516672797663648278537377690 / 10^29 by
    norm_num [startY, rightBound, stride]]
  simpa only [Nat.cast_ofNat] using
    exp_bounds 909516672797663648278537377690
      891211376962107785499084867574227677136052751018481
      891211376962107785499084867574227677136052751018482
      (by norm_num) (by norm_num [start, scale]) (by norm_num [start, scale])
      (by decide +kernel) (by decide +kernel)

-- Bound the numerator and denominator independently before cross multiplication.
private theorem phi_enclosure {x y l u v w a b : ℝ}
    (ex : l ≤ Real.exp x ∧ Real.exp x ≤ u)
    (ey : v ≤ Real.exp y ∧ Real.exp y ≤ w)
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a * ((u-1)/x + (w-1)/y) < y * ((l-1)/x) + x * ((v-1)/y) - 2)
    (hu : y * ((u-1)/x) + x * ((w-1)/y) - 2 < b * ((l-1)/x + (v-1)/y)) :
    a < phi x y ∧ phi x y < b := by
  have xl : (l-1)/x ≤ F x := div_le_div_of_nonneg_right (sub_le_sub_right ex.1 _) hx.le
  have xu : F x ≤ (u-1)/x := div_le_div_of_nonneg_right (sub_le_sub_right ex.2 _) hx.le
  have yl : (v-1)/y ≤ F y := div_le_div_of_nonneg_right (sub_le_sub_right ey.1 _) hy.le
  have yu : F y ≤ (w-1)/y := div_le_div_of_nonneg_right (sub_le_sub_right ey.2 _) hy.le
  have hd := add_pos (F_pos hx) (F_pos hy)
  rw [phi, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · exact (mul_le_mul_of_nonneg_left (add_le_add xu yu) ha).trans_lt
      (hl.trans_le (sub_le_sub_right (add_le_add
        (mul_le_mul_of_nonneg_left xl hy.le) (mul_le_mul_of_nonneg_left yl hx.le)) 2))
  · exact (sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left xu hy.le)
      (mul_le_mul_of_nonneg_left yu hx.le)) 2).trans_lt
      (hu.trans_le (mul_le_mul_of_nonneg_left (add_le_add xl yl) hb))

private theorem start_phi :
    6556933265486124962158073173172916734673 / 10^39 < phi startX startY ∧
    phi startX startY < 6556933265486124962158073173172916734674 / 10^39 := by
  apply phi_enclosure exp_x exp_y
  all_goals norm_num [startX, startY]

private theorem end_phi :
    6556933265486124962158073173172768998654 / 10^39 <
      phi (startX + stride) (startY + rightBound * stride) ∧
    phi (startX + stride) (startY + rightBound * stride) <
      6556933265486124962158073173172768998655 / 10^39 := by
  apply phi_enclosure exp_u exp_v
  all_goals norm_num [startX, startY, stride, rightBound]

theorem finite_score_bounds :
    -1478 / 10^34 <
      phi (startX + stride) (startY + rightBound * stride) - phi startX startY ∧
    phi (startX + stride) (startY + rightBound * stride) - phi startX startY <
      -1477 / 10^34 := by
  constructor
  · exact lt_trans (by norm_num) (sub_lt_sub end_phi.1 start_phi.2)
  · exact lt_trans (sub_lt_sub end_phi.2 start_phi.1) (by norm_num)

theorem finite_conditions :
    0 < startX ∧ startX < startY ∧ 0 < stride ∧
    startX + stride ≤ startY + rightBound * stride := by
  norm_num [startX, startY, stride, rightBound]

theorem finite_ratio_deriv_neg :
    deriv (fun t => density startX startY t /
      density (startX + stride) (startY + rightBound * stride) t) 1 < 0 := by
  obtain ⟨hx, hxy, hh, he⟩ := finite_conditions
  have hy := hx.trans hxy
  have hu := add_pos hx hh
  have hv := hu.trans_le he
  rw [(ratio_deriv hx hy hu hv one_pos).deriv]
  simp only [mul_one, div_one]
  exact mul_neg_of_pos_of_neg
    (div_pos (density_pos hx hy one_pos) (density_pos hu hv one_pos))
    (finite_score_bounds.2.trans (by norm_num))

theorem finite_not_monotone :
    ¬ MonotoneOn (fun t => density startX startY t /
      density (startX + stride) (startY + rightBound * stride) t) (Ioi 0) := by
  intro hm
  have hd := hm.derivWithin_nonneg (x := 1)
  rw [derivWithin_of_isOpen isOpen_Ioi (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr one_pos)] at hd
  exact finite_ratio_deriv_neg.not_ge hd

#print axioms startX
#print axioms startY
#print axioms stride
#print axioms finite_score_bounds
#print axioms finite_conditions
#print axioms finite_ratio_deriv_neg
#print axioms finite_not_monotone

end CriticalDirection
