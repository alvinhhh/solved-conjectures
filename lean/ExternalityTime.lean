import Mathlib

/-!
# Deviation probabilities at an independent random time

For a fixed deviation threshold ε > 0, take
`p u t = P(|F(t) - t Z| > ε u)`. Independence of the time with law μ
identifies the required probability with the integral of this kernel.
The results below start from that integral. The small-time estimate is
the one obtained by Markov's inequality, with ε absorbed in its constant.
-/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set
open scoped Topology

namespace ExternalityTime

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- A bound on three successive regions. The middle region is charged to
the whole tail above d, so atoms at d and b need no continuity hypothesis. -/
theorem integral_le_three_regions
    (hsupp : ∀ᵐ t ∂μ, 0 ≤ t) {f g : ℝ → ℝ} {d b η κ : ℝ}
    (hdb : d ≤ b) (hη : 0 ≤ η) (hf : Integrable f μ)
    (hg : IntegrableOn g (Icc 0 d) μ)
    (hsmall : ∀ t ∈ Icc 0 d, f t ≤ g t)
    (hmiddle : ∀ t ∈ Ioc d b, f t ≤ η)
    (hlarge : ∀ t ∈ Ioi b, f t ≤ κ) :
    (∫ t, f t ∂μ) ≤ (∫ t in Icc 0 d, g t ∂μ) +
      μ.real (Ioi d) * η + μ.real (Ioi b) * κ := by
  have h₁ := hg.integrable_indicator measurableSet_Icc
  have h₂ := (integrable_const (μ := μ) η).indicator (measurableSet_Ioi (a := d))
  have h₃ := (integrable_const (μ := μ) κ).indicator (measurableSet_Ioi (a := b))
  refine (integral_mono_ae hf ((h₁.add h₂).add h₃) ?_).trans_eq ?_
  · filter_upwards [hsupp] with t ht
    rw [Pi.add_apply, Pi.add_apply]
    by_cases htd : t ≤ d
    · have hx : t ∈ Icc 0 d := ⟨ht, htd⟩
      have hy : t ∉ Ioi d := not_lt.mpr htd
      have hz : t ∉ Ioi b := not_lt.mpr (htd.trans hdb)
      rw [indicator_of_mem hx, indicator_of_notMem hy, indicator_of_notMem hz,
        add_zero, add_zero]
      exact hsmall t hx
    · have hx : t ∉ Icc 0 d := fun h => htd h.2
      have hy : t ∈ Ioi d := lt_of_not_ge htd
      rw [indicator_of_notMem hx, indicator_of_mem hy, zero_add]
      by_cases htb : t ≤ b
      · have hz : t ∉ Ioi b := not_lt.mpr htb
        rw [indicator_of_notMem hz, add_zero]
        exact hmiddle t ⟨hy, htb⟩
      · have hz : t ∈ Ioi b := lt_of_not_ge htb
        rw [indicator_of_mem hz]
        exact (hlarge t hz).trans (le_add_of_nonneg_left hη)
  · rw [integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂,
      integral_indicator measurableSet_Icc, integral_indicator_const η measurableSet_Ioi,
      integral_indicator_const κ measurableSet_Ioi, smul_eq_mul, smul_eq_mul]

#print axioms integral_le_three_regions

/-- The truncated moment includes the atom at zero and the upper endpoint. -/
noncomputable def truncatedMoment (ν : Measure ℝ) (q x : ℝ) : ℝ :=
  ∫ t in Icc 0 x, (1 + t) ^ q ∂ν

#print axioms truncatedMoment

private theorem power_integrable {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    IntegrableOn (fun t : ℝ => (1 + t) ^ q) (Icc 0 x) μ := by
  have hadd : Continuous (fun t : ℝ => 1 + t) := continuous_const.add continuous_id
  have hc : Continuous (fun t : ℝ => (1 + t) ^ q) :=
    (Real.continuous_rpow_const hq).comp hadd
  exact hc.integrableOn_Icc

private theorem small_scale {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ K * δ ^ r < ε := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim := (hid.rpow_const_nhds_zero hr).const_mul K
  rw [mul_zero] at hlim
  have hp : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and (((tendsto_order.mp hid).2 (1 / 2) (by norm_num)).and
    ((tendsto_order.mp hlim).2 ε hε))).exists

private theorem moment_step (hsupp : ∀ᵐ t ∂μ, 0 ≤ t) {q d u : ℝ}
    (hq : 0 ≤ q) (hd : 0 ≤ d) (hdu : d ≤ u) (hu : 1 ≤ u) :
    truncatedMoment μ q u ≤ truncatedMoment μ q d + μ.real (Ioi d) * (2 * u) ^ q := by
  have hf := (power_integrable (μ := μ) hq u).integrable_indicator measurableSet_Icc
  have h := integral_le_three_regions hsupp hdu
    (Real.rpow_nonneg (show 0 ≤ 2 * u by linarith) q) hf
    (power_integrable hq d) (κ := 0)
    (by
      intro t ht
      have hx : t ∈ Icc 0 u := ⟨ht.1, ht.2.trans hdu⟩
      exact le_of_eq (indicator_of_mem hx _))
    (by
      intro t ht
      have ht₀ := hd.trans ht.1.le
      rw [indicator_of_mem (show t ∈ Icc 0 u from ⟨ht₀, ht.2⟩)]
      exact Real.rpow_le_rpow (add_nonneg zero_le_one ht₀) (by linarith only [hu, ht.2]) hq)
    (by
      intro t ht
      have hut : u < t := ht
      have hn : t ∉ Icc 0 u := fun hx => hut.not_ge hx.2
      exact le_of_eq (indicator_of_notMem hn _))
  rw [integral_indicator measurableSet_Icc, mul_zero, add_zero] at h
  exact h

private theorem moment_mono {q : ℝ} (hq : 0 ≤ q) :
    Monotone (truncatedMoment μ q) := by
  intro d u hdu
  refine setIntegral_mono_set (s := Icc 0 d) (power_integrable (μ := μ) hq u) ?_ ?_
  · filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Icc (a := (0 : ℝ)) (b := u))]
      with t ht
    exact Real.rpow_nonneg (add_nonneg zero_le_one ht.1) _
  · refine Eventually.of_forall ?_
    intro t
    change t ∈ Icc 0 d → t ∈ Icc 0 u
    exact fun ht => ⟨ht.1, ht.2.trans hdu⟩

/-- A one-sided truncated moment estimate from regular variation. At a
fixed scale δ the contribution of the preceding scale contracts by at
least a factor of two. Iterating gives a single constant for all u ≥ 1. -/
theorem truncatedMoment_bound
    (hsupp : ∀ᵐ t ∂μ, 0 ≤ t) {a q : ℝ} (ha : 0 < a) (haq : a < q)
    (hpos : ∀ u : ℝ, 0 < u → 0 < μ.real (Ioi u))
    (hRV : ∀ c : ℝ, 0 < c → Tendsto
      (fun u : ℝ => μ.real (Ioi (c * u)) / μ.real (Ioi u)) atTop (𝓝 (c ^ (-a)))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 1 ≤ u →
      truncatedMoment μ q u ≤ B * u ^ q * μ.real (Ioi u) := by
  let H := fun x : ℝ => μ.real (Ioi x)
  have hq := (ha.trans haq).le
  obtain ⟨δ, hδ, hδ₂, hcut⟩ :=
    small_scale (sub_pos.mpr haq) (show (0 : ℝ) < 1 / 2 by norm_num) 1
  rw [one_mul, sub_eq_add_neg, Real.rpow_add hδ] at hcut
  have hcontract := (tendsto_order.mp ((hRV δ hδ).const_mul (δ ^ q))).2 (1 / 2) hcut
  have hratio := (tendsto_order.mp (hRV δ hδ)).2 (δ ^ (-a) + 1) (lt_add_one _)
  have hscale : Tendsto (fun u : ℝ => δ * u) atTop atTop :=
    tendsto_id.const_mul_atTop hδ
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and
      ((hscale.eventually (eventually_ge_atTop 1)).and (hcontract.and hratio)))
  have hU₁ : 1 ≤ U := (hU U le_rfl).1
  have hU₀ : 0 < H U := hpos U (zero_lt_one.trans_le hU₁)
  let B := max (truncatedMoment μ q U / H U) (2 * ((δ ^ (-a) + 1) * (2 : ℝ) ^ q))
  have hB₂ : 2 * ((δ ^ (-a) + 1) * (2 : ℝ) ^ q) ≤ B := le_max_right _ _
  have hB : 0 ≤ B := le_trans (by positivity) hB₂
  refine ⟨B, hB, ?_⟩
  have hbound : ∀ n : ℕ, ∀ u : ℝ, 1 ≤ u → u ≤ n →
      truncatedMoment μ q u ≤ B * u ^ q * H u := by
    intro n
    induction n with
    | zero =>
      intro u hu hn
      norm_num at hn
      linarith only [hu, hn]
    | succ n ih =>
      intro u hu hn
      have hu₀ : 0 < u := zero_lt_one.trans_le hu
      have hHu : 0 < H u := hpos u hu₀
      by_cases huU : u ≤ U
      · have hbase : truncatedMoment μ q U / H U ≤ B := le_max_left _ _
        have htail : H U ≤ H u := measureReal_mono (μ := μ) (Ioi_subset_Ioi huU)
        exact (moment_mono (μ := μ) hq huU).trans (((div_le_iff₀ hU₀).mp hbase).trans
          (mul_le_mul (le_mul_of_one_le_right hB (Real.one_le_rpow hu hq))
            htail hU₀.le (mul_nonneg hB (Real.rpow_nonneg hu₀.le q))))
      have hgt := lt_of_not_ge huU
      obtain ⟨_, hδu, h₁, h₂⟩ := hU u hgt.le
      have hhalf : δ * u ≤ u / 2 := by
        linarith only [mul_lt_mul_of_pos_right hδ₂ hu₀]
      have hprev : δ * u ≤ n := by
        rw [Nat.cast_succ] at hn
        linarith only [hhalf, hδu, hn]
      have h₁' : δ ^ q * H (δ * u) ≤ 1 / 2 * H u := by
        apply (div_le_iff₀ hHu).mp
        rw [mul_div_assoc]
        exact h₁.le
      have h₂' : H (δ * u) ≤ (δ ^ (-a) + 1) * H u :=
        (div_le_iff₀ hHu).mp h₂.le
      have hdu : δ * u ≤ u := by linarith only [hhalf, hu₀]
      refine (moment_step hsupp hq (mul_pos hδ hu₀).le hdu hu).trans ?_
      calc
        _ ≤ B * (δ * u) ^ q * H (δ * u) + H (δ * u) * (2 * u) ^ q :=
          add_le_add (ih (δ * u) hδu hprev) le_rfl
        _ = (B * (δ ^ q * H (δ * u)) + H (δ * u) * (2 : ℝ) ^ q) * u ^ q := by
          rw [Real.mul_rpow hδ.le hu₀.le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu₀.le]
          ring
        _ ≤ (B * (1 / 2 * H u) + ((δ ^ (-a) + 1) * H u) * (2 : ℝ) ^ q) * u ^ q :=
          mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left h₁' hB)
              (mul_le_mul_of_nonneg_right h₂' (by positivity))) (by positivity)
        _ = (B / 2 + (δ ^ (-a) + 1) * (2 : ℝ) ^ q) * (H u * u ^ q) := by ring
        _ ≤ B * (H u * u ^ q) :=
          mul_le_mul_of_nonneg_right (by linarith only [hB₂]) (by positivity)
        _ = B * u ^ q * H u := by ring
  intro u hu
  obtain ⟨n, hn⟩ := exists_nat_gt u
  exact hbound n u hu hn.le

#print axioms truncatedMoment_bound

/-- Independent-time approximation for a measurable conditional deviation
kernel, with a fixed deviation threshold absorbed into C.

The bounds on p are needed only for positive u and nonnegative t.
The middle-region hypothesis asks for uniform convergence to zero on
δu < t ≤ Mu for each fixed 0 < δ < 1 < M. No rate is required there. -/
theorem tendsto_independent_time
    (hsupp : ∀ᵐ t ∂μ, 0 ≤ t) {a q C : ℝ}
    (ha : 0 < a) (haq : a < q) (hC : 0 ≤ C)
    (hpos : ∀ u : ℝ, 0 < u → 0 < μ.real (Ioi u))
    (hRV : ∀ c : ℝ, 0 < c → Tendsto
      (fun u : ℝ => μ.real (Ioi (c * u)) / μ.real (Ioi u)) atTop (𝓝 (c ^ (-a))))
    (p : ℝ → ℝ → ℝ)
    (hmeas : ∀ u : ℝ, 0 < u → Measurable (p u))
    (hprob : ∀ u : ℝ, 0 < u → ∀ t : ℝ, 0 ≤ t → p u t ∈ Icc (0 : ℝ) 1)
    (hmarkov : ∀ u : ℝ, 0 < u → ∀ t : ℝ, 0 ≤ t → p u t ≤ C * ((1 + t) / u) ^ q)
    (hmiddle : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ M : ℝ, 1 < M → ∀ η : ℝ, 0 < η →
      ∀ᶠ u : ℝ in atTop, ∀ t ∈ Ioc (δ * u) (M * u), p u t ≤ η) :
    Tendsto (fun u : ℝ => (∫ t, p u t ∂μ) / μ.real (Ioi u)) atTop (𝓝 0) := by
  obtain ⟨B, _, hmoment⟩ := truncatedMoment_bound hsupp ha haq hpos hRV
  have hnonneg (u : ℝ) (hu : 0 < u) : ∀ᵐ t ∂μ, 0 ≤ p u t :=
    hsupp.mono fun t ht => (hprob u hu t ht).1
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact hb.trans_le (div_nonneg (integral_nonneg_of_ae (hnonneg u hu)) (hpos u hu).le)
  intro ε hε
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hδ₂, hsmall⟩ := small_scale (sub_pos.mpr haq) hε₃ (C * B)
  have hδ₁ : δ < 1 := by linarith only [hδ₂]
  obtain ⟨M, hM₁, hlarge⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_order.mp (tendsto_rpow_neg_atTop ha)).2 (ε / 3) hε₃)).exists
  have hM := zero_lt_one.trans hM₁
  let η := ε / 3 / δ ^ (-a)
  have hη : 0 < η := div_pos hε₃ (Real.rpow_pos_of_pos hδ _)
  have hηeq : δ ^ (-a) * η = ε / 3 :=
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne'
  have hsum : C * B * δ ^ q * δ ^ (-a) + δ ^ (-a) * η + M ^ (-a) < ε := by
    rw [mul_assoc (C * B), ← Real.rpow_add hδ, ← sub_eq_add_neg, hηeq]
    linarith only [hsmall, hlarge]
  have hlim := (((hRV δ hδ).const_mul (C * B * δ ^ q)).add
    ((hRV δ hδ).mul_const η)).add (hRV M hM)
  have hscale : Tendsto (fun u : ℝ => δ * u) atTop atTop :=
    tendsto_id.const_mul_atTop hδ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hscale.eventually (eventually_ge_atTop 1),
    hmiddle δ hδ hδ₁ M hM₁ η hη, (tendsto_order.mp hlim).2 ε hsum] with u hu hδu hmid hupper
  have hf : Integrable (p u) μ :=
    (integrable_const (μ := μ) (1 : ℝ)).mono_nonneg
      (hmeas u hu).aestronglyMeasurable (hnonneg u hu)
      (hsupp.mono fun t ht => (hprob u hu t ht).2)
  have hg : IntegrableOn (fun t : ℝ => C / u ^ q * (1 + t) ^ q) (Icc 0 (δ * u)) μ :=
    Integrable.const_mul (power_integrable (μ := μ) (ha.trans haq).le (δ * u)) (C / u ^ q)
  have hdb := mul_le_mul_of_nonneg_right (hδ₁.trans hM₁).le hu.le
  have hsplit := integral_le_three_regions hsupp hdb hη.le hf hg
    (by
      intro t ht
      refine (hmarkov u hu t ht.1).trans_eq ?_
      rw [Real.div_rpow (add_nonneg zero_le_one ht.1) hu.le]
      ring)
    hmid (κ := 1) (fun t ht => (hprob u hu t ((mul_pos hM hu).trans ht).le).2)
  rw [integral_const_mul, mul_one] at hsplit
  have hpow := Real.rpow_pos_of_pos hu q
  have hfirst : C / u ^ q * truncatedMoment μ q (δ * u) ≤
      C * B * δ ^ q * μ.real (Ioi (δ * u)) := by
    calc
      _ ≤ C / u ^ q * (B * (δ * u) ^ q * μ.real (Ioi (δ * u))) :=
        mul_le_mul_of_nonneg_left (hmoment (δ * u) hδu) (div_nonneg hC hpow.le)
      _ = C * B * δ ^ q * μ.real (Ioi (δ * u)) * (u ^ q / u ^ q) := by
        rw [Real.mul_rpow hδ.le hu.le]
        ring
      _ = _ := by rw [div_self hpow.ne', mul_one]
  refine lt_of_le_of_lt ?_ hupper
  refine (div_le_div_of_nonneg_right
    (hsplit.trans (add_le_add (add_le_add hfirst le_rfl) le_rfl)) (hpos u hu).le).trans_eq ?_
  ring

#print axioms tendsto_independent_time

end ExternalityTime
