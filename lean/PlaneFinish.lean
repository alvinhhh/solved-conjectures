import PlaneRem
import PlaneKernel
import PlaneAsymptotic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Reduction of the signed gap estimate to a finite time window. -/

namespace SteinerTime
open Real
noncomputable section
universe u

def WindowEstimate : Prop :=
    ∃ C R : ℝ, 0 < C ∧ 2 ≤ R ∧
      ∀ (β : Type u) [Fintype β] [DecidableEq β] (D : Family β) (s : ℕ),
      Steiner D s → R ≤ rep β s →
      let r := rep β s
      let p := prob β s
      let A := leftEnd (sizeR β) r
      let B := rightEnd r
      0 ≤ A ∧ A ≤ B ∧ comp D p A ≤ C/r^4 ∧ comp (full β s) p A ≤ C/r^4 ∧
      ∀ t ∈ Set.Icc A B,
        |comp (full β s) p t - comp D p t -
          tau β s / (2*r^2) * t^2 * kernel (Fintype.card β) 3 t|
          ≤ C * (Real.log r)^3 / r^4

private def cubicCost : ℝ := 5^3 * (Nat.factorial 3 : ℝ) * exp ((3 : ℕ) : ℝ)

private theorem cubic_nonneg : 0 ≤ cubicCost := by
  unfold cubicCost
  positivity

/-- One application of the mean value theorem on a compact interval. -/
private theorem from_right (F G : ℝ → ℝ) (B M : ℝ) (hB : 0 < B)
    (hd : ∀ t, HasDerivAt F (G t) t)
    (hg : ∀ t ∈ Set.Ioo 0 B, |G t| ≤ M) :
    |F 0| ≤ |F B| + B*M := by
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope F G hB
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  rw [sub_zero, eq_div_iff hB.ne'] at h
  calc
    _ = |F B + -(G t * B)| := by rw [h, neg_sub, add_sub_cancel]
    _ ≤ |F B| + |-(G t * B)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg, abs_mul, abs_of_pos hB, mul_comm (|G t|)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg t ht) hB.le)

private theorem scaled_diff_le {x y a z b c : ℝ}
    (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b) (ha : a ∈ Set.Icc 0 1)
    (hz : |z| ≤ c) : |x-y-a*z| ≤ b+c := by
  have haz : |a*z| ≤ c := by
    rw [abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hz
  obtain ⟨h₁, h₂⟩ := abs_le.mp haz
  exact abs_le.mpr ⟨by linarith only [hx.1, hy.2, h₂], by linarith only [hx.2, hy.1, h₁]⟩

private theorem early_bound (n : ℕ) (r C a u v t : ℝ)
    (hn : 0 < (n:ℝ)) (hr : 0 < r) (hl : 1 ≤ log r) (hC : 0 < C)
    (ha : a ∈ Set.Icc 0 1) (ht : 0 ≤ t)
    (hle : t ≤ leftEnd n r) (hB : t ≤ rightEnd r)
    (hu : u ∈ Set.Icc 0 (C/r^4)) (hv : v ∈ Set.Icc 0 (C/r^4)) :
    |u - v - a * t^2 * kernel n 3 t| ≤ (C+64*cubicCost)*(log r)^3 / r^4 := by
  have hp : 0 < log r := by linarith only [hl]
  have hlambda : 5 * log r ≤ (n:ℝ) * exp (-t) := by
    have h := exp_le_exp_of_le (neg_le_neg hle)
    rw [leftEnd, exp_neg, exp_log (by positivity), inv_div] at h
    have hm := mul_le_mul_of_nonneg_left h hn.le
    rw [mul_div_cancel₀ _ hn.ne'] at hm
    exact hm
  have hk : kernel n 3 t ≤ cubicCost / r^4 := kernel_early n 3 t r ht hr hlambda
  have hkp := (kernel_bounds n 3 t ht).1
  have hcost := cubic_nonneg
  have hmain : |t^2 * kernel n 3 t| ≤ (8*log r)^2 * (cubicCost/r^4) := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hkp)]
    exact mul_le_mul (pow_le_pow_left₀ ht hB 2) hk hkp (sq_nonneg _)
  rw [mul_assoc a]
  refine (scaled_diff_le hu hv ha hmain).trans ?_
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 3)) hC.le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 3)) hcost
  linarith only [h₁, h₂]

private theorem right_small (n : ℕ) (r : ℝ) (hr : 1 ≤ r) (hn : (n:ℝ) ≤ r^2) :
    (n:ℝ) * exp (-(rightEnd r)) ≤ 1/r^4 := by
  have hr' : 0 < r := by linarith
  have he : exp (8 * log r) = r^8 := by
    simpa only [Nat.cast_ofNat, exp_log hr'] using exp_nat_mul (log r) 8
  rw [rightEnd, exp_neg, he, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := hn.trans (pow_le_pow_right₀ hr (by decide : 2 ≤ 4))
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r^4)]

private theorem terminal_bound (n : ℕ) (r a u v : ℝ) (hr : 1 ≤ r)
    (hl : 1 ≤ log r) (hn : (n:ℝ) ≤ r^2) (ha : a ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Icc 0 ((n:ℝ)*exp (-(rightEnd r))))
    (hv : v ∈ Set.Icc 0 ((n:ℝ)*exp (-(rightEnd r))))
    (hprim : ∀ t : ℝ, 0 ≤ t → (n:ℝ)*exp (-t) ≤ 1 →
      |primitive n t| ≤ 20*(1+t)^2*((n:ℝ)*exp (-t))^3) :
    |u - v - a * primitive n (rightEnd r)| ≤ 1621 * (log r)^4 / r^4 := by
  have hr' : 0 < r := by linarith
  have hB : 0 ≤ rightEnd r := by unfold rightEnd; linarith only [hl]
  have hy := right_small n r hr hn
  have hy' := hy.trans (div_le_self zero_le_one (one_le_pow₀ hr))
  have hpow := (pow_le_of_le_one (by positivity) hy' (by decide : 3 ≠ 0)).trans hy
  have hs : (1+rightEnd r)^2 ≤ (9*log r)^2 :=
    pow_le_pow_left₀ (by positivity) (by unfold rightEnd; linarith only [hl]) 2
  have hp := (hprim _ hB hy').trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 20))
      hpow (by positivity) (by positivity))
  refine (scaled_diff_le hu hv ha hp).trans ?_
  refine (add_le_add hy le_rfl).trans ?_
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [one_le_pow₀ hl (n := 4), pow_le_pow_right₀ hl (by decide : 2 ≤ 4)]

private theorem coeff_unit (r τ : ℝ) (hr : 1 ≤ r)
    (hτ : 1/(2*r) ≤ τ ∧ τ ≤ 1/r) : τ/(2*r^2) ∈ Set.Icc (0 : ℝ) 1 := by
  have hr' : 0 < r := by linarith
  have hτ₀ : 0 ≤ τ := le_trans (by positivity) hτ.1
  have hτ₁ := hτ.2.trans (div_le_self zero_le_one hr)
  exact ⟨by positivity, (div_le_self hτ₀ (by linarith only [one_le_pow₀ hr (n := 2)])).trans hτ₁⟩

/-- The finite window controls the signed, scaled gap uniformly over all designs. -/
theorem gap_of_window (hw : WindowEstimate.{u}) : GapEstimate.{u} := by
  obtain ⟨C, R, hC, hR, hwindow⟩ := hw
  have hc := cubic_nonneg
  refine ⟨1621 + 8*(C+64*cubicCost), max R (exp 1), by positivity,
    hR.trans (le_max_left _ _), ?_⟩
  intro β _ _ D s hd hrep
  let n := Fintype.card β
  let r := rep β s
  let p := prob β s
  let A := leftEnd (sizeR β) r
  let B := rightEnd r
  let a := tau β s / (2*r^2)
  let E := full β s
  obtain ⟨hrR, hre⟩ := max_le_iff.mp hrep
  have hr : 0 < r := rep_pos D s hd
  have hp : 0 < p := prob_pos D s hd
  have hr₁ : 1 ≤ r := le_trans (by norm_num : (1:ℝ) ≤ 2) (hR.trans hrR)
  have hl : 1 ≤ log r := (le_log_iff_exp_le hr).mpr hre
  have hB : 0 < B := by unfold B rightEnd; linarith only [hl]
  have ha : a ∈ Set.Icc (0:ℝ) 1 := coeff_unit _ _ hr₁ (tau_bounds D s hd)
  have hn : 3 ≤ n := hd.small.trans hd.proper.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsize : (n:ℝ) ≤ r^2 := (size_bounds D s hd).2
  obtain ⟨_, _, hDA, hEA, hwin⟩ := hwindow β D s hd hrR
  obtain ⟨hD₀, hD', hDB⟩ := remTime_spec D p (fair_design D s hd)
  obtain ⟨hE₀, hE', hEB⟩ := remTime_spec E p (fair_full D s hd)
  obtain ⟨hV₀, hV', hVB⟩ := primitive_spec n hn
  let F : ℝ → ℝ := fun t => remTime D p t - remTime E p t - a * primitive n t
  let G : ℝ → ℝ := fun t => -(comp E p t - comp D p t - a * t^2 * kernel n 3 t)
  have hder (t : ℝ) : HasDerivAt F (G t) t := by
    rw [show G t = (comp D p t - 1) - (comp E p t - 1) -
        a * (-t^2 * kernel n 3 t) by unfold G; ring]
    exact ((hD' t).sub (hE' t)).sub ((hV' t).const_mul a)
  have hbound (t : ℝ) (ht : t ∈ Set.Ioo 0 B) :
      |G t| ≤ (C+64*cubicCost)*(log r)^3 / r^4 := by
    unfold G
    rw [abs_neg]
    rcases le_total t A with htA | hAt
    · obtain ⟨hu, hu'⟩ := comp_mono E p t A hp ht.1.le htA
      obtain ⟨hv, hv'⟩ := comp_mono D p t A hp ht.1.le htA
      exact early_bound n r C a _ _ t hn' hr hl hC ha ht.1.le htA ht.2.le
        ⟨hu, hu'.trans hEA⟩ ⟨hv, hv'.trans hDA⟩
    · have hC' : C ≤ C + 64*cubicCost := le_add_of_nonneg_right (by positivity)
      have hlog : 0 ≤ log r := by linarith only [hl]
      exact (hwin t ⟨hAt, ht.2.le⟩).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
  have hright : |F B| ≤ 1621 * (log r)^4 / r^4 :=
    terminal_bound n r a _ _ hr₁ hl hsize ha (hDB B hB.le) (hEB B hB.le) hVB
  have hzero : F 0 = scaledGap D s - tau β s / (6*r^2) * center n := by
    unfold F
    rw [hD₀, hE₀, ← hV₀]
    change p * mean D - p * mean E - tau β s / (2*r^2) * primitive n 0 =
      p * (mean D - mean E) - tau β s / (6*r^2) * (3 * primitive n 0)
    field_simp
    ring
  change |scaledGap D s - tau β s / (6*r^2) * center n| ≤
    (1621 + 8*(C+64*cubicCost)) * (log r)^4 / r^4
  rw [← hzero]
  refine (from_right F G B _ hB hder hbound).trans ?_
  refine (add_le_add hright le_rfl).trans (le_of_eq ?_)
  unfold B rightEnd
  ring

end
end SteinerTime

#print axioms SteinerTime.gap_of_window
