import SevenOverlap

/-! Every allowable support containing a disjoint pair has an isolated member. -/

namespace SevenCoupons
noncomputable section
open Finset

def Isolated (p : Law) (x : Triple) : Prop :=
  ∀ y, 0 < p y → y ≠ x → meet x y = 0

theorem next_pair (p : Law) (h : NoSingle p) (x : Triple) (hx : 0 < p x)
    (hn : ¬Isolated p x) : ∃ z, 0 < p z ∧ meet x z = 2 := by
  unfold Isolated at hn
  push Not at hn
  obtain ⟨z,hz,hne,hpos⟩ := hn
  have ha := h x z hx hz
  have hb := meet_le x z
  have hc := mt (full_meet x z).mp (Ne.symm hne)
  exact ⟨z,hz,by omega⟩

theorem common_neighbor (p : Law) (h : NoSingle p) (x y z : Triple)
    (hy : 0 < p y) (hz : 0 < p z) (hd : meet x y = 0) (ha : meet x z = 2) :
    meet y z = 0 := by
  have hn := h y z hy hz
  have hr := possible x y z
  unfold regions at hr
  omega

theorem zero_inter (x y : Triple) (h : meet x y = 0) : x.val ∩ y.val = ∅ :=
  card_eq_zero.mp h

theorem isolate (p : Law) (h : NoSingle p) (x y : Triple)
    (hx : 0 < p x) (hy : 0 < p y) (hd : meet x y = 0) :
    Isolated p x ∨ Isolated p y := by
  by_contra! hn
  obtain ⟨z,hz,hxz⟩ := next_pair p h x hx hn.1
  obtain ⟨w,hw,hyw⟩ := next_pair p h y hy hn.2
  have hyz := common_neighbor p h x y z hy hz hd hxz
  have hxw := common_neighbor p h y x w hx hw ((meet_comm y x).trans hd) hyw
  have hzw := common_neighbor p h x w z hw hz hxw hxz
  have hc := card_union_add_card_inter (x.val ∪ z.val) (y.val ∪ w.val)
  have hl : ((x.val ∪ z.val) ∪ (y.val ∪ w.val)).card ≤ 7 :=
    (card_le_card (subset_univ _)).trans_eq all_seven
  have hi : (x.val ∪ z.val) ∩ (y.val ∪ w.val) = ∅ := by
    rw [union_inter_distrib_right, inter_union_distrib_left, inter_union_distrib_left,
      zero_inter x y hd, zero_inter x w hxw, zero_inter z y ((meet_comm z y).trans hyz),
      zero_inter z w ((meet_comm z w).trans hzw)]
    simp
  rw [hi, card_empty] at hc
  have h₁ := card_union_add_card_inter x.val z.val
  have h₂ := card_union_add_card_inter y.val w.val
  rw [x.property,z.property] at h₁
  rw [y.property,w.property] at h₂
  unfold meet at hxz hyw
  omega

theorem complement_meet (x y z : Triple) (hy : meet x y = 0) (hz : meet x z = 0) :
    2 ≤ meet y z := by
  have hr := possible x y z
  unfold regions at hr
  omega

theorem complement_area (x y z w : Triple) (hy : meet x y = 0) (hz : meet x z = 0)
    (hw : meet x w = 0) : joined y z w ≤ 4 ∧ 0 < common y z w := by
  have hs : y.val ∪ z.val ∪ w.val ⊆ rest x := by
    intro i hi
    have hass : ∀ a : Triple, meet x a = 0 → i ∈ a.val → i ∉ x.val := by
      intro a ha hm hi'
      have hmem := mem_inter.mpr ⟨hi',hm⟩
      rw [zero_inter x a ha] at hmem
      exact notMem_empty i hmem
    have hnx : i ∉ x.val := by
      rw [mem_union,mem_union] at hi
      rcases hi with (hi|hi)|hi
      · exact hass y hy hi
      · exact hass z hz hi
      · exact hass w hw hi
    simp [rest, hnx]
  have hl : joined y z w ≤ 4 := (card_le_card hs).trans_eq (rest_four x)
  refine ⟨hl,?_⟩
  have hi := card_union_add_card_inter (y.val ∩ z.val) w.val
  have hh : (y.val ∩ z.val ∪ w.val).card ≤ 4 :=
    (card_le_card (union_subset_union
      (inter_subset_left.trans subset_union_left) (Subset.refl _))).trans hl
  have hv := complement_meet x y z hy hz
  rw [w.property] at hi
  unfold common meet at *
  omega

end
end SevenCoupons
