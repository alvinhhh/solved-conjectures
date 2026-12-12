import IVEvent
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Inverse

open Set

private theorem ratio_le {f f' g g' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hab : a < b) (hp : ∀ t ∈ Icc a b, 0 < g t)
    (hs : ∀ t ∈ Ioo a b, 0 ≤ f' t * g t - f t * g' t) :
    f a / g a ≤ f b / g b := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (f / g)
    (fun t => (f' t * g t - f t * g' t) / g t ^ 2) hab
    (cf.continuousOn.div cg.continuousOn fun x hx => (hp x hx).ne')
    (fun x hx => (hf x).div (hg x) (hp x (Ioo_subset_Icc_self hx)).ne')
  have h := div_nonneg (hs t ht) (sq_nonneg (g t))
  rw [he, le_div_iff₀ (sub_pos.mpr hab), zero_mul, sub_nonneg] at h
  exact h

private theorem square_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

-- On each side choose the closest point to a putative violation with the correct sign.
private theorem sign_cross {d d' : ℝ → ℝ} (hd : ∀ t, HasDerivAt d (d' t) t)
    (hl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ d t → 0 ≤ d' t * (1-t) - d t * (-1))
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, d t ≤ 0 → 0 ≤ d' t * t^2 - d t * (2*t))
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (he : d z = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (t-z) * d t := by
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  intro t ht
  rcases le_total t z with htz | hzt
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htz) ?_
    by_contra! h
    have hc : IsCompact (Icc t z ∩ {x | d x ≤ 0}) :=
      isCompact_Icc.inter_right (isClosed_le cd continuous_const)
    obtain ⟨b, hb⟩ := hc.exists_isLeast ⟨z, ⟨htz, le_rfl⟩, he.le⟩
    have htb : t < b := hb.1.1.1.lt_of_ne (fun e => h.not_ge (e.symm ▸ hb.1.2 : d t ≤ 0))
    have hp : ∀ x ∈ Icc t b, 0 < 1 - x :=
      fun _ hx => sub_pos.mpr ((hx.2.trans hb.1.1.2).trans_lt hz.2)
    have hm := ratio_le hd (g := fun x => 1-x) (g' := fun _ => -1)
      (fun x => (hasDerivAt_id' x).const_sub 1) htb hp (by
        intro x hx
        apply hl x ⟨ht.1.trans_lt hx.1, hx.2.trans_le hb.1.1.2 |>.trans hz.2⟩
        exact le_of_not_gt fun hn =>
          hx.2.not_ge (hb.2 ⟨⟨hx.1.le, hx.2.le.trans hb.1.1.2⟩, hn.le⟩))
    exact (div_pos h (hp t ⟨le_rfl, htb.le⟩)).not_ge
      (hm.trans (div_nonpos_of_nonpos_of_nonneg hb.1.2 (hp b ⟨htb.le, le_rfl⟩).le))
  · refine mul_nonneg (sub_nonneg.mpr hzt) ?_
    by_contra! h
    have hc : IsCompact (Icc z t ∩ {x | 0 ≤ d x}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const cd)
    obtain ⟨a, ha⟩ := hc.exists_isGreatest ⟨z, ⟨le_rfl, hzt⟩, he.ge⟩
    have hat : a < t := ha.1.1.2.lt_of_ne (fun e => h.not_ge (e ▸ ha.1.2 : 0 ≤ d t))
    have hp : ∀ x ∈ Icc a t, 0 < x^2 :=
      fun _ hx => pow_pos (hz.1.trans_le (ha.1.1.1.trans hx.1)) _
    have hm := ratio_le hd square_deriv hat hp (by
      intro x hx
      apply hr x ⟨(hz.1.trans_le ha.1.1.1).trans hx.1, hx.2.trans_le ht.2⟩
      exact le_of_not_gt fun hn =>
        hx.1.not_ge (ha.2 ⟨⟨ha.1.1.1.trans hx.1.le, hx.2.le⟩, hn.le⟩))
    exact (div_neg_of_neg_of_pos h (hp t ⟨hat.le, le_rfl⟩)).not_ge
      ((div_nonneg ha.1.2 (hp a ⟨le_rfl, hat.le⟩).le).trans hm)

private theorem cross_of_lower {q h h' : ℝ → ℝ} (hd : Differentiable ℝ q)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, low t (q t) ≤ t * (1-t) * deriv q t)
    (dh : ∀ t, HasDerivAt h (h' t) t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, t * (1-t) * h' t ≤ low t (h t))
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (he : q z = h z) : Cross q h z := by
  refine sign_cross (d := fun t => q t - h t) (d' := fun t => deriv q t - h' t)
    (fun t => (hd t).hasDerivAt.sub (dh t)) ?_ ?_ hz (sub_eq_zero.mpr he)
  · intro t ht hpos
    have hlow := hb t ht
    simp only [low, le_min_iff] at hlow
    obtain ⟨h₁, h₂, h₃⟩ := hlow
    have hm := mul_nonneg (sub_nonneg.mpr ht.2.le) hpos
    have hl : t * (1-t) * h' t - t * (q t - h t) ≤ low t (q t) :=
      le_min (by linarith only [h₁, hm, hpos])
        (le_min (by linarith only [h₂, hm]) (by linarith only [h₃]))
    apply nonneg_of_mul_nonneg_right _ ht.1
    linarith only [hl.trans (hs t ht)]
  · intro t ht hneg
    have hlow := hb t ht
    simp only [low, le_min_iff] at hlow
    obtain ⟨h₁, h₂, h₃⟩ := hlow
    have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) hneg
    have hl : t * (1-t) * h' t + 2 * (1-t) * (q t - h t) ≤ low t (q t) :=
      le_min (by linarith only [h₁])
        (le_min (by linarith only [h₂, hneg]) (by linarith only [h₃, hm, hneg]))
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ht.2)
    linarith only [mul_le_mul_of_nonneg_left (hl.trans (hs t ht)) ht.1.le]

theorem cross_barrier {q : ℝ → ℝ} (hd : Differentiable ℝ q)
    (hs : ∀ t ∈ Set.Ioo (0:ℝ) 1, low t (q t) ≤ t * (1-t) * deriv q t)
    {z c : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    (q z = c*z^2 → Cross q (fun t => c*t^2) z) ∧
    (q z = z^2+c*z*(1-z) → Cross q (fun t => t^2+c*t*(1-t)) z) := by
  constructor
  · intro he
    refine cross_of_lower (h' := fun t => c * (2*t)) hd hs
      (fun t => (square_deriv t).const_mul c) ?_ hz he
    intro t ht
    have h₁ := mul_nonneg (sub_nonneg.mpr hc.2) (sq_nonneg t)
    have h₂ := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
    have h₃ : 0 ≤ (1-t) * (t-c*t^2) :=
      mul_nonneg (sub_nonneg.mpr ht.2.le) (by linarith only [h₁, h₂])
    exact le_min (by linarith only)
      (le_min (by linarith only [h₁]) (by linarith only [h₁, h₃]))
  · intro he
    refine cross_of_lower (h := fun t => t^2+c*t*(1-t))
      (h' := fun t => 2*t + (c * (1-t) + c*t * (-1))) hd hs
      (fun t => (square_deriv t).add ((hasDerivAt_const_mul (x := t) c).mul
        ((hasDerivAt_id' t).const_sub 1))) ?_ hz he
    intro t ht
    have hm := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
    have h₁ := mul_nonneg hc.1 hm
    have h₂ := mul_nonneg (sub_nonneg.mpr ht.2.le)
      (mul_nonneg (sub_nonneg.mpr hc.2) hm)
    exact le_min (by linarith only [h₁])
      (le_min (by linarith only) (by linarith only [h₂]))

end Inverse

#print axioms Inverse.cross_barrier
