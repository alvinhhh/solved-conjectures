import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter Topology

namespace YangContact

/-- Tangency of the logarithms at an interior point of equality. -/
theorem contact {N U : ℝ → ℝ} {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hN : DifferentiableAt ℝ N x) (hn : 0 < N x)
    (hu : HasDerivAt (fun t => Real.log (U t)) u x)
    (upper : ∀ t ∈ Ioo (0 : ℝ) 1, N t ≤ U t) (touch : U x = N x) :
    u = deriv N x / N x := by
  have hmin : IsLocalMin (fun t => Real.log (U t) - Real.log (N t)) x := by
    unfold IsLocalMin IsMinFilter
    filter_upwards [isOpen_Ioo.mem_nhds hx, hN.continuousAt.eventually (eventually_gt_nhds hn)]
      with t ht htpos
    change Real.log (U x) - Real.log (N x) ≤ Real.log (U t) - Real.log (N t)
    rw [touch, sub_self, sub_nonneg]
    exact Real.log_le_log htpos (upper t ht)
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hu.sub (hN.hasDerivAt.log hn.ne')))

/-- At contact with one upper curve, any upper curve with a different
logarithmic derivative is strictly above the target. -/
theorem strict_at_contact {N U V : ℝ → ℝ} {x u v : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hN : DifferentiableAt ℝ N x) (hn : 0 < N x)
    (hu : HasDerivAt (fun t => Real.log (U t)) u x)
    (hv : HasDerivAt (fun t => Real.log (V t)) v x) (hne : u ≠ v)
    (upperU : ∀ t ∈ Ioo (0 : ℝ) 1, N t ≤ U t)
    (upperV : ∀ t ∈ Ioo (0 : ℝ) 1, N t ≤ V t) (touch : U x = N x) :
    U x < V x := by
  rw [touch]
  refine lt_of_le_of_ne (upperV x hx) fun he => hne ?_
  exact (contact hx hN hn hu upperU touch).trans (contact hx hN hn hv upperV he.symm).symm

/-- A positive constant times the normalized power mean of 1 and x. -/
noncomputable def scaled (b p x : ℝ) : ℝ := b * ((1 + x ^ p) / 2) ^ (1 / p)

noncomputable def slope (p x : ℝ) : ℝ := x ^ (p - 1) / (1 + x ^ p)

theorem scaled_pos {b p x : ℝ} (hb : 0 < b) (hx : 0 < x) : 0 < scaled b p x := by
  unfold scaled
  positivity

theorem log_scaled {b p x : ℝ} (hb : 0 < b) (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (scaled b p t)) (slope p x) x := by
  have hbase : 0 < (1 + x ^ p) / 2 := by positivity
  have h := (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_add 1).div_const 2)
  have hd := ((h.log hbase.ne').const_mul (1 / p)).const_add (Real.log b)
  have he : 1 / p * (p * x ^ (p - 1) / 2 / ((1 + x ^ p) / 2)) = slope p x := by
    unfold slope
    rw [div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_div,
      ← mul_div_assoc, inv_mul_cancel_left₀ hp.ne']
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with t ht
  have ht' : 0 < (1 + t ^ p) / 2 := by positivity
  unfold scaled
  rw [Real.log_mul hb.ne' (Real.rpow_pos_of_pos ht' _).ne', Real.log_rpow ht']

theorem slope_lt {x p q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hpq : p < q) :
    slope q x < slope p x := by
  have h := Real.rpow_lt_rpow_of_exponent_gt hx.1 hx.2 hpq
  have hq := Real.rpow_pos_of_pos hx.1 q
  have hp := Real.rpow_pos_of_pos hx.1 p
  unfold slope
  rw [Real.rpow_sub_one hx.1.ne', Real.rpow_sub_one hx.1.ne',
    div_lt_div_iff₀ (add_pos zero_lt_one hq) (add_pos zero_lt_one hp), div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hx.1]
  linarith

/-- For two sharp bounds, assume the target is positive and differentiable
at their respective interior contacts. The bounds reverse strict order there,
and their sole intersection in the open unit interval lies between the contacts. -/
theorem sharp_crossing {N : ℝ → ℝ} {a b p q x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hpq : p < q)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hdx : DifferentiableAt ℝ N x) (hdy : DifferentiableAt ℝ N y)
    (hU : ∀ t ∈ Ioo (0 : ℝ) 1, N t ≤ scaled a p t)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1, N t ≤ scaled b q t)
    (tx : scaled a p x = N x) (ty : scaled b q y = N y) :
    scaled a p x < scaled b q x ∧ scaled b q y < scaled a p y ∧ x < y ∧
    ∃ z ∈ Ioo x y, scaled a p z = scaled b q z ∧
      ∀ w ∈ Ioo (0 : ℝ) 1, scaled a p w = scaled b q w → w = z := by
  have hq := hp.trans hpq
  have left := strict_at_contact hx hdx (tx ▸ scaled_pos (p := p) ha hx.1 : 0 < N x)
    (log_scaled ha hp hx.1) (log_scaled hb hq hx.1) (slope_lt hx hpq).ne' hU hV tx
  have right := strict_at_contact hy hdy (ty ▸ scaled_pos (p := q) hb hy.1 : 0 < N y)
    (log_scaled hb hq hy.1) (log_scaled ha hp hy.1) (slope_lt hy hpq).ne hV hU ty
  let f := fun t => Real.log (scaled b q t) - Real.log (scaled a p t)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (slope q t - slope p t) t :=
    fun t ht => (log_scaled hb hq ht.1).sub (log_scaled ha hp ht.1)
  have hc : ContinuousOn f (Ioo (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have anti : StrictAntiOn f (Ioo (0 : ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) hc
    intro t ht
    have h := interior_subset ht
    rw [(hd t h).deriv]
    exact sub_neg.mpr (slope_lt h hpq)
  have fx : 0 < f x := sub_pos.mpr (Real.log_lt_log (scaled_pos ha hx.1) left)
  have fy : f y < 0 := sub_neg.mpr (Real.log_lt_log (scaled_pos hb hy.1) right)
  have xy : x < y := lt_of_not_ge fun hyx =>
    (fy.trans fx).not_ge (anti.antitoneOn hy hx hyx)
  have sub : Icc x y ⊆ Ioo (0 : ℝ) 1 :=
    fun _ ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' xy.le (hc.mono sub)
    (show (0 : ℝ) ∈ Icc (f y) (f x) from ⟨fy.le, fx.le⟩)
  have xz : x < z := lt_of_le_of_ne hz.1 fun e => fx.ne (hz0.symm.trans (congrArg f e.symm))
  have zy : z < y := lt_of_le_of_ne hz.2 fun e => fy.ne ((congrArg f e.symm).trans hz0)
  refine ⟨left, right, xy, z, ⟨xz, zy⟩, ?_, ?_⟩
  · exact Real.log_injOn_pos (scaled_pos (p := p) ha (sub hz).1) (scaled_pos (p := q) hb (sub hz).1)
      (sub_eq_zero.mp hz0).symm
  · intro w hw he
    apply anti.injOn hw (sub hz)
    rw [hz0]
    exact sub_eq_zero.mpr (congrArg Real.log he.symm)

end YangContact

#print axioms YangContact.contact
#print axioms YangContact.strict_at_contact
#print axioms YangContact.scaled_pos
#print axioms YangContact.log_scaled
#print axioms YangContact.slope_lt
#print axioms YangContact.sharp_crossing
