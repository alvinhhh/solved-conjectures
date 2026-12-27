import SevenLabels

/-! At a mean below three the isolated partition must use every label. -/
namespace SevenCoupons
noncomputable section
open Finset

theorem isolated_anchor (p : Law) (R : Value) (h : Clock p R) (x : Triple) (hi : Isolated p x) :
    (1 - p x) * R x.val = 1 := by
  have hh : x.val ≠ ∅ := by
    intro ht
    have hc := x.property
    rw [ht,card_empty] at hc
    omega
  have ha : transit p R x.val = p x * R x.val := by
    rw [transit,partition_avg p h.valid x hi,inter_self]
    have he : ∑ i ∈ rest x, p (label x i) * R (x.val ∩ (label x i).val) = 0 := by
      refine sum_eq_zero ?_
      intro i hm
      rw [zero_inter _ _ (label_apart x hm),h.empty,mul_zero]
    rw [he,add_zero]
  have he := h.recurs x.val
  rw [indicator_one _ hh,loss,ha] at he
  linarith

theorem isolated_clock (p : Law) (R : Value) (h : Clock p R) (x : Triple) (hi : Isolated p x) :
    R univ = 1 + p x * R x.val + ∑ i ∈ rest x, p (label x i) * R (label x i).val := by
  have he := h.recurs univ
  rw [indicator_one _ univ_nonempty.ne_empty,loss,transit,partition_avg p h.valid x hi] at he
  simp only [univ_inter] at he
  linarith

theorem reciprocal_minorant (a r : ℝ) (ha : 0 < a) (h : a * r = 1) :
    4 * (1 - a) ≤ r := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith [sq_nonneg (2*a-1)]

theorem full_labels (p : Law) (R : Value) (h : Clock p R) (hr : R univ < 3)
    (x : Triple) (hx : 0 < p x) (hi : Isolated p x) (i : Point) (hm : i ∈ rest x) :
    0 < p (label x i) := by
  by_contra! hn
  have h0 := le_antisymm hn (h.valid.nonneg _)
  have hs : p x * R {i} = 1 := by
    have hc := h.recurs {i}
    rw [indicator_one _ (singleton_ne_empty _),partition_loss p h.valid x hi R h.empty _
      (singleton_subset_iff.mpr hm),sum_singleton,h0,zero_mul,add_zero] at hc
    exact hc
  have ha := isolated_anchor p R h x hi
  have hu : 0 < 1 - p x := by
    by_contra! hl
    have ht := mul_nonpos_of_nonpos_of_nonneg hl (clock_nonneg p R h x.val)
    rw [ha] at ht
    norm_num at ht
  have hl : (1-p x)*R {i} ≤ ∑ j ∈ rest x, p (label x j) * R (label x j).val := by
    rw [← partition_total p h.valid x hi,sum_mul]
    apply sum_le_sum
    intro j hj
    by_cases e : j = i
    · rw [e,h0,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (h.valid.nonneg _)
    apply clock_mono p R h
    rw [label_val x hj,singleton_subset_iff]
    exact mem_erase.mpr ⟨Ne.symm e,hm⟩
  have h₁ := mul_le_mul_of_nonneg_left (reciprocal_minorant _ _ hu ha) hx.le
  have h₂ := mul_le_mul_of_nonneg_left (reciprocal_minorant _ _ hx hs) hu.le
  rw [isolated_clock p R h x hi] at hr
  nlinarith [sq_nonneg (2*p x-1)]

theorem second_mono (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    {s t : Region} (hst : s ⊆ t) : G s ≤ G t := by
  have hd : ∀ u, loss p (restrictV G s) u ≤ loss p (restrictV G t) u := by
    intro u
    rw [loss_restrict,loss_restrict,g.recurs,g.recurs]
    exact clock_mono p R h (inter_subset_inter (Subset.refl _) hst)
  simpa only [restrictV,univ_inter] using
    comparison p R h _ _ (by simp [restrictV]) hd univ

end
end SevenCoupons
