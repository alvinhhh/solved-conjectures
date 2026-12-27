import SevenMean
import SevenSurvival
import Mathlib.Analysis.SpecificLimits.Basic

/-! Expected collection time as a sum of failure probabilities. -/
namespace SevenCoupons
noncomputable section
open Finset Filter Topology

def partialMean (p : Law) (n : ℕ) (s : Region) : ℝ :=
  ∑ i ∈ range n, uncovered p i s

theorem partial_next (p : Law) (n : ℕ) (s : Region) :
    partialMean p (n+1) s = indicator s + transit p (partialMean p n) s := by
  unfold partialMean transit
  rw [sum_range_succ',avg_sum p (range n) (fun x i => uncovered p i (s ∩ x.val)),add_comm]
  have he : uncovered p 0 s = indicator s := by
    rw [uncovered,indicator]
    by_cases hs : s = ∅ <;> simp [hs,card_eq_zero,nonempty_iff_ne_empty]
  rw [he]
  congr 1

theorem partial_error (p : Law) (R : Value) (h : Clock p R) (n : ℕ) (s : Region) :
    0 ≤ R s - partialMean p n s ∧
      R s - partialMean p n s ≤ R univ * uncovered p n s := by
  induction n generalizing s with
  | zero =>
    simp only [partialMean,range_zero,sum_empty,sub_zero,uncovered]
    refine ⟨clock_nonneg p R h s,?_⟩
    split
    · rename_i hs
      rw [card_eq_zero.mp hs,h.empty,mul_zero]
    · rw [mul_one]; exact clock_mono p R h (subset_univ s)
  | succ n ih =>
    have hr := h.recurs s
    rw [loss] at hr
    rw [partial_next,← hr,sub_add_eq_sub_sub,sub_sub_cancel,transit,transit,
      ← avg_sub,uncovered,← avg_scale]
    refine ⟨avg_pos _ _ h.valid.nonneg fun x => (ih _).1,?_⟩
    exact sum_le_sum (s := (univ : Finset Triple)) fun x _ =>
      mul_le_mul_of_nonneg_left (ih (s ∩ x.val)).2 (h.valid.nonneg x)

theorem clock_hasSum (p : Law) (R : Value) (h : Clock p R) :
    HasSum (fun n => uncovered p n univ) (R univ) := by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset Point) (missed p) univ_nonempty
  have hm : missed p i < 1 := sub_pos.mp (marginal_small p R h i)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (missed_nonneg p h.valid i) hm
  have hz : Tendsto (fun n : ℕ => R univ * (7 * missed p i ^ n)) atTop (𝓝 0) := by
    simpa using (ht.const_mul 7).const_mul (R univ)
  have he : Tendsto (fun n => R univ - partialMean p n univ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun n => (partial_error p R h n univ).1) ?_
    intro n
    exact (partial_error p R h n univ).2.trans
      (mul_le_mul_of_nonneg_left (largest_upper p h.valid n _ (fun j => hi j (mem_univ j)))
        (clock_nonneg p R h univ))
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => uncovered_nonneg p h.valid n univ) _).mpr
  change Tendsto (fun n => partialMean p n univ) atTop (𝓝 (R univ))
  simpa only [sub_zero,sub_sub_cancel] using he.const_sub (R univ)

theorem missed_lower (p : Law) (hp : Distribution p) (i : Point) (n : ℕ)
    (s : Region) (hi : i ∈ s) : missed p i ^ n ≤ uncovered p n s := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero,uncovered,ite_eq_right (card_pos.mpr ⟨i,hi⟩).ne']
  | succ n ih =>
    rw [pow_succ,uncovered]
    change _ * avg p (fun x => has x i) ≤ _
    rw [← avg_scale]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hp.nonneg x)
    by_cases hx : i ∈ x.val
    · simp only [has,hx,ite_true,mul_one]
      exact ih (s ∩ x.val) (mem_inter.mpr ⟨hi,hx⟩)
    · simp only [has,hx,ite_false,mul_zero]
      exact uncovered_nonneg p hp n _

theorem summable_regular (p : Law) (hp : Distribution p)
    (h : Summable (fun n => uncovered p n univ)) : ProperLaw p := by
  intro i
  by_contra! he
  have hi : 1 ≤ missed p i := sub_nonpos.mp he
  have ht : (1:ℝ) ≤ 0 := ge_of_tendsto h.tendsto_atTop_zero
    (Eventually.of_forall fun n => (one_le_pow₀ hi).trans (missed_lower p hp i n _ (mem_univ i)))
  norm_num at ht

end
end SevenCoupons
