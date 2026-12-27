import SevenExchange

/-! Stationarity on the complementary triples gives their exact weights. -/
namespace SevenCoupons
noncomputable section
open Finset

theorem erase_two (s : Region) (i j : Point) (hi : i ∈ s) (hne : i ≠ j) :
    insert i ((s.erase i).erase j) = s.erase j := by
  ext k
  by_cases hk : k = i
  · subst k
    simp [hi,hne]
  · simp [hk]

theorem best_label_bound (p : Law) (R : Value) (h : Clock p R) (hr : R univ ≤ 297/100)
    (hb : Best R) (x : Triple) (hx : 0 < p x) (hi : Isolated p x)
    (i j : Point) (h₁ : i ∈ rest x) (h₂ : j ∈ rest x) :
    p (label x j) ≤ p (label x i) := by
  by_contra! hw
  have hn : i ≠ j := by intro e; rw [e] at hw; exact lt_irrefl _ hw
  have hf := full_labels p R h (by linarith) x hx hi
  have g := built_second p R h
  have hd := (ordered_labels p R _ h g x hi hf i j h₁ h₂ hw
    (((rest x).erase i).erase j) ((erase_subset _ _).trans (erase_subset _ _))
    (fun e => notMem_erase _ _ (mem_erase.mp e).2) (notMem_erase _ _)).2
  rw [insert_erase (mem_erase.mpr ⟨Ne.symm hn,h₂⟩),
    erase_two _ i j h₁ hn,← label_val x h₁,← label_val x h₂] at hd
  exact (first_order p R _ h g hr hb (label x i) (label x j) (hf j h₂)).not_gt hd

theorem optimal_form (p : Law) (R : Value) (h : Clock p R) (hr : R univ ≤ 297/100)
    (hb : Best R) : ∃ x : Triple, 0 < p x ∧ p x < 1 ∧ p = blockLaw x (p x) := by
  obtain ⟨x,hx,hi⟩ := mean_isolation p R h hr hb
  have hu : p x < 1 := by
    by_contra! hl
    have ht := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (clock_nonneg p R h x.val)
    rw [isolated_anchor p R h x hi] at ht
    norm_num at ht
  refine ⟨x,hx,hu,?_⟩
  have he : ∀ i ∈ rest x, p (label x i) = (1 - p x)/4 := by
    intro i hm
    have ht : ∑ j ∈ rest x, p (label x j) = ∑ _j ∈ rest x, p (label x i) := by
      refine sum_congr rfl ?_
      intro j hj
      exact le_antisymm (best_label_bound p R h hr hb x hx hi i j hm hj)
        (best_label_bound p R h hr hb x hx hi j i hj hm)
    rw [partition_total p h.valid x hi,sum_const,rest_four,nsmul_eq_mul] at ht
    norm_num at ht
    linarith
  funext y
  by_cases hy : y = x
  · subst y
    exact (block_properties x _).2.1.symm
  by_cases ha : meet x y = 0
  · obtain ⟨i,hm,heq⟩ := label_exists x y ha
    have ht := he i hm
    rw [heq] at ht
    simp [blockLaw,mass,apart,Ne.symm hy,ha,ht]
  have hz : p y = 0 := le_antisymm (not_lt.mp (fun hpos => ha (hi y hpos hy))) (h.valid.nonneg _)
  simp [blockLaw,mass,apart,Ne.symm hy,ha,hz]

theorem block_label (x : Triple) (a : ℝ) (i : Point) (hm : i ∈ rest x) :
    blockLaw x a (label x i) = (1-a)/4 := by
  simp [blockLaw,mass,apart,Ne.symm (label_other x hm),label_apart x hm]

theorem block_proper (x : Triple) (a : ℝ) (ha : 0 < a) (hu : a < 1) :
    ProperLaw (blockLaw x a) := by
  have hp := block_distribution x a ha.le hu.le
  intro i
  have hh : ∃ y : Triple, 0 < blockLaw x a y ∧ i ∉ y.val := by
    by_cases hi : i ∈ x.val
    · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (rest x).card by rw [rest_four]; decide)
      refine ⟨label x j,?_,?_⟩
      · rw [block_label x a j hj]; exact div_pos (sub_pos.mpr hu) (by norm_num)
      · rw [label_val x hj]
        exact fun hit => (mem_sdiff.mp (mem_erase.mp hit).2).2 hi
    exact ⟨x,by rw [(block_properties x a).2.1]; exact ha,hi⟩
  obtain ⟨y,hy,hn⟩ := hh
  have hh := avg_at (blockLaw x a) (fun z => 1 - has z i) hp
    (by intro z; dsimp only [has]; split <;> norm_num)
    y hy (by simp [has,hn])
  rw [avg_sub,avg_const _ hp.total] at hh
  exact hh

end
end SevenCoupons
