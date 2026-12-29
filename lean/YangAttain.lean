import YangLocal
import YangChord

open Set Filter Topology
noncomputable section
namespace YangSharp

private theorem ns_tendsto_one_left : Tendsto ns (𝓝[<] 1) (𝓝 1) := by
  let d := fun x : ℝ => 2 * Real.arsinh ((1 - x) / (1 + x))
  have hd₁ : d 1 = 0 := by simp [d, Real.arsinh_zero]
  have hd : HasDerivAt d (-1) 1 := by
    have h := hasDerivAt_id' (1 : ℝ)
    have ht := (h.const_sub 1).div (h.const_add 1) (by norm_num)
    have ha := ht.arsinh.const_mul 2
    norm_num [smul_eq_mul] at ha
    exact ha
  have hs := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
  have hinv := (hs.inv₀ (by norm_num)).neg
  simp only [slope_def_field, hd₁, sub_zero, inv_div, ← neg_div, neg_sub,
    inv_neg, inv_one, neg_neg] at hinv
  exact hinv

private theorem power_continuous {p : ℝ} (hp : 1 < p) (x : ℝ) :
    ContinuousAt (power p) x := by
  have hp₀ : 0 ≤ p := by linarith
  have h := (continuousAt_id' x).rpow_const (Or.inr hp₀)
  exact ((continuousAt_const.add h).div_const 2).rpow_const (Or.inr (by positivity))

theorem attain {p : ℝ} (hp : 1 < p) (h0 : 1 ≤ ns 0 / power p 0) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ns x / power p x = beta p ∧
      IsLocalMax (fun y => ns y / power p y) x := by
  let f := fun y => ns y / power p y
  obtain ⟨a, ha, hbetter⟩ := above_zero hp
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 1) := by
    have hpow : Tendsto (power p) (𝓝[<] 1) (𝓝 1) := by
      have h₁ : power p 1 = 1 := by norm_num [power]
      simpa only [h₁] using ((power_continuous hp 1).continuousWithinAt (s := Iio 1)).tendsto
    have h := ns_tendsto_one_left.div hpow one_ne_zero
    rw [div_one] at h
    exact h
  have htail : {y | f y < f a} ∈ 𝓝[<] (1 : ℝ) :=
    hlim.eventually (gt_mem_nhds (h0.trans_lt hbetter))
  obtain ⟨b, hb, hsmall⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp htail
  have hab : a ≤ b := le_of_not_gt fun h => lt_irrefl (f a) (hsmall ⟨h, ha.2⟩)
  have hcont : ContinuousOn f (Icc 0 b) := by
    intro x hx
    have hcontactRatio := hx.1
    have hx₁ : x < 1 := lt_of_le_of_lt hx.2 hb
    have hden : 0 < 1 + x := by positivity
    have ha' := Real.arsinh_pos_iff.mpr (div_pos (sub_pos.mpr hx₁) hden)
    have hn : ContinuousAt ns x := by
      have hi := continuousAt_id' x
      have h₁ : ContinuousAt (fun _ : ℝ => (1 : ℝ)) x := continuousAt_const
      have h₂ : ContinuousAt (fun _ : ℝ => (2 : ℝ)) x := continuousAt_const
      have ht := (h₁.sub hi).div (h₁.add hi) hden.ne'
      exact (h₁.sub hi).div (h₂.mul ht.arsinh)
        (mul_pos (show (0 : ℝ) < 2 by norm_num) ha').ne'
    have hpos : 0 < power p x := by unfold power; positivity
    exact (hn.div (power_continuous hp x) hpos.ne').continuousWithinAt
  have ha' : a ∈ Icc (0 : ℝ) b := ⟨ha.1.le, hab⟩
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha'⟩ hcont
  have hax := isMaxOn_iff.mp hmax a ha'
  have hx' : x ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_lt hx.2 hb⟩
    rintro rfl
    exact (not_lt_of_ge hax) hbetter
  have hm : IsMaxOn f (Ioo (0 : ℝ) 1) x := by
    apply isMaxOn_iff.mpr
    intro y hy
    rcases le_or_gt y b with h | h
    · exact isMaxOn_iff.mp hmax y ⟨hy.1.le, h⟩
    · exact le_trans (le_of_lt (hsmall ⟨h, hy.2⟩)) hax
  have hg : IsGreatest (f '' Ioo (0 : ℝ) 1) (f x) := by
    refine ⟨mem_image_of_mem f hx', ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMaxOn_iff.mp hm y hy
  exact ⟨x, hx', hg.csSup_eq.symm, hm.isLocalMax (isOpen_Ioo.mem_nhds hx')⟩

end YangSharp
