import SevenEqual

/-! Evaluation of the mean on a partition law using residual set size. -/
namespace SevenCoupons
noncomputable section
open Finset

def portion (a : ℝ) (n : ℕ) : ℝ := n * ((1-a)/4)

def blockTime (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1 + portion a (n+1) * blockTime a n) / (a + portion a (n+1))

def meanAt (a : ℝ) : ℝ := 1/(1-a) + 16/(3+a) + 16/(1+3*a) - 12/(1+a) - 2

theorem block_by_size (x : Triple) (a : ℝ) (ha : 0 < a) (hu : a < 1)
    (R : Value) (h : Clock (blockLaw x a) R) (n : ℕ)
    (s : Region) (hs : s ⊆ rest x) (hc : s.card = n) :
    R s = blockTime a n := by
  induction n generalizing s with
  | zero => rw [card_eq_zero.mp hc,h.empty,blockTime]
  | succ n ih =>
    have hh : s ≠ ∅ := by intro e; rw [e,card_empty] at hc; omega
    have ht := h.recurs s
    rw [indicator_one _ hh, partition_loss _ h.valid x (block_properties x a).1 _ h.empty s hs,
      (block_properties x a).2.1] at ht
    have he : (∑ i ∈ s, blockLaw x a (label x i) * (R s - R (s.erase i))) =
        portion a (n+1) * (R s - blockTime a n) := by
      calc
        _ = ∑ _i ∈ s, (1-a)/4 * (R s - blockTime a n) := by
          refine sum_congr rfl ?_
          intro i hi
          rw [block_label x a i (hs hi),ih (s.erase i) ((erase_subset _ _).trans hs)
            (by rw [card_erase_of_mem hi,hc]; omega)]
        _ = _ := by rw [sum_const,nsmul_eq_mul,hc,portion,mul_assoc]
    rw [he] at ht
    have hw : 0 ≤ portion a (n+1) := by
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr hu.le) (by norm_num))
    rw [blockTime,eq_div_iff (add_pos_of_pos_of_nonneg ha hw).ne']
    linarith

theorem block_three_cost (a : ℝ) (ha : 0 < a) :
    blockTime a 3 = 4/(3+a) + 12/(1+3*a) - 6/(1+a) := by
  norm_num [blockTime,portion]
  have h₁ : 0 < 1 + 3*a := by linarith
  have h₂ : 0 < 1 + a := by linarith
  have h₃ : 0 < 3 + a := by linarith
  rw [show a + (1-a)/4 = (1+3*a)/4 by ring,
      show a + 2*((1-a)/4) = (1+a)/2 by ring,
      show a + 3*((1-a)/4) = (3+a)/4 by ring]
  field_simp
  ring

theorem block_expected (x : Triple) (a : ℝ) (ha : 0 < a) (hu : a < 1)
    (R : Value) (h : Clock (blockLaw x a) R) :
    R univ = meanAt a := by
  have hi := (block_properties x a).1
  have hw := (block_properties x a).2.1
  have hc := isolated_anchor _ _ h x hi
  rw [hw] at hc
  have he : R x.val = 1/(1-a) := (eq_div_iff (sub_pos.mpr hu).ne').mpr (by linarith)
  have hd : ∑ i ∈ rest x, blockLaw x a (label x i) * R (label x i).val =
      (1-a) * blockTime a 3 := by
    calc
      _ = ∑ i ∈ rest x, blockLaw x a (label x i) * blockTime a 3 := by
        refine sum_congr rfl ?_
        intro i hi'
        exact congrArg (blockLaw x a (label x i) * ·)
          (block_by_size x a ha hu _ h 3 _ ((rest_iff _ _).mpr (label_apart x hi'))
            (label x i).property)
      _ = _ := by rw [← sum_mul,partition_total _ h.valid x hi,hw]
  rw [isolated_clock _ _ h x hi,hd,hw,he,block_three_cost a ha,meanAt]
  have h₀ : 0 < 1-a := by linarith
  field_simp
  ring

theorem family_clock (x : Triple) (a : ℝ) (ha : 0 < a) (hu : a < 1) :
    ∃ R : Value, Clock (blockLaw x a) R ∧ R univ = meanAt a := by
  have h := built_clock _ (block_distribution x a ha.le hu.le) (block_proper x a ha hu)
  exact ⟨_,h,block_expected x a ha hu _ h⟩

theorem reference_mean : meanAt (49/100) < 297/100 := by
  norm_num [meanAt]

end
end SevenCoupons
