import SevenCases

/-! Global optima, recognition of every optimizer, and attaining laws. -/

namespace SevenCoupons
noncomputable section
open Finset

theorem rest_iff (x y : Triple) : y.val ⊆ rest x ↔ meet x y = 0 := by
  constructor
  · intro h
    apply card_eq_zero.mpr
    ext i
    simp only [mem_inter, notMem_empty, iff_false]
    exact fun hi => (mem_sdiff.mp (h hi.2)).2 hi.1
  · intro h i hi
    refine mem_sdiff.mpr ⟨mem_univ i, ?_⟩
    intro hx
    have hm := mem_inter.mpr ⟨hx, hi⟩
    rw [zero_inter x y h] at hm
    exact notMem_empty i hm

theorem four_neighbors (x : Triple) :
    (univ.filter fun y : Triple => meet x y = 0).card = 4 := by
  let f : Triple ↪ Finset Point := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (univ.filter fun y : Triple => meet x y = 0).map f =
      powersetCard 3 (rest x) := by
    ext s
    rw [mem_map,mem_powersetCard]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(rest_iff x y).mpr (mem_filter.mp hy).2, y.property⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨s,hc⟩,mem_filter.mpr ⟨mem_univ _, (rest_iff x ⟨s,hc⟩).mp hs⟩,rfl⟩
  rw [← card_map (f := f), he, card_powersetCard, rest_four]
  decide

theorem sum_apart (x : Triple) : ∑ y, apart x y = 4 := by
  unfold apart
  rw [← sum_filter, sum_const, four_neighbors, nsmul_eq_mul]
  norm_num

def blockLaw (x : Triple) (t : ℝ) : Law :=
  fun y => t * mass x y + ((1-t)/4) * apart x y

theorem block_distribution (x : Triple) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Distribution (blockLaw x t) := by
  constructor
  · intro y
    unfold blockLaw
    exact add_nonneg (mul_nonneg ht (by unfold mass; split <;> norm_num))
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hu) (by norm_num))
        (by unfold apart; split <;> norm_num))
  · unfold blockLaw
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_apart]
    have hm : ∑ y, mass x y = 1 := by simp [mass]
    rw [hm]
    ring

theorem block_properties (x : Triple) (t : ℝ) :
    Isolated (blockLaw x t) x ∧ blockLaw x t x = t ∧
    ∀ y, 0 < blockLaw x t y → y ≠ x → blockLaw x t y = (1-t)/4 := by
  have hi : Isolated (blockLaw x t) x := by
    intro y hy hn
    by_contra hc
    simp [blockLaw, mass, apart, Ne.symm hn, hc] at hy
  refine ⟨hi, ?_, ?_⟩
  · simp [blockLaw, mass, apart, meet_self]
  · intro y hy hn
    simp [blockLaw, mass, apart, hi y hy hn, Ne.symm hn]

theorem smaller_mass_uniform (p : Law) (hp : Distribution p) (hf : DrawForm p) :
    ∃ x, p = blockLaw x (1/3) := by
  obtain ⟨x,hi,hx,hw⟩ := hf
  have hb := block_distribution x (1/3) (by norm_num) (by norm_num)
  have hs : ∀ y, 0 < p y → p y = blockLaw x (1/3) y := by
    intro y hy
    by_cases he : y = x
    · subst y
      exact hx.trans (block_properties x _).2.1.symm
    · rw [hw y hy he]
      norm_num [blockLaw, mass, apart, hi y hy he, Ne.symm he]
  have hsum : ∑ y, (blockLaw x (1/3) y - p y) = 0 := by
    rw [sum_sub_distrib, hb.total, hp.total, sub_self]
  have hl : ∀ y, 0 ≤ blockLaw x (1/3) y - p y := by
    intro y
    rcases (hp.nonneg y).eq_or_lt with h|h
    · rw [← h, sub_zero]
      exact hb.nonneg y
    · exact sub_nonneg.mpr (hs y h).le
  refine ⟨x,funext fun y => ?_⟩
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun y _ => hl y)).mp hsum y (mem_univ _))).symm

theorem attained (x : Triple) :
    (Distribution (blockLaw x (1/2)) ∧ cube (blockLaw x (1/2)) omitted = 3 / 4) ∧
    (Distribution (blockLaw x (1/3)) ∧ cube (blockLaw x (1/3)) drawn = 1 / 3) := by
  have po := block_distribution x (1/2) (by norm_num) (by norm_num)
  have pd := block_distribution x (1/3) (by norm_num) (by norm_num)
  have ho := block_properties x (1/2)
  have hd := block_properties x (1/3)
  refine ⟨⟨po,omit_sufficient _ po ⟨x,ho.1,ho.2.1⟩⟩,
    ⟨pd,draw_sufficient _ pd ⟨x,hd.1,hd.2.1,?_⟩⟩⟩
  intro y hy he
  rw [hd.2.2 y hy he]
  norm_num

theorem three_draws (p : Law) (hp : Distribution p) :
    (cube p omitted ≤ 3 / 4 ∧ (cube p omitted = 3 / 4 ↔ OmitForm p)) ∧
    (cube p drawn ≤ 1 / 3 ∧ (cube p drawn = 1 / 3 ↔ ∃ x, p = blockLaw x (1/3))) := by
  have hb := three_draw_bounds p hp.nonneg hp.total
  refine ⟨⟨hb.1,omit_necessary p hp,omit_sufficient p hp⟩,
    ⟨hb.2,fun he => smaller_mass_uniform p hp (draw_necessary p hp he),?_⟩⟩
  rintro ⟨x,rfl⟩
  exact (attained x).2.2

end
end SevenCoupons
