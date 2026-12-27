import SevenMoments

/-! Equality rules out two positive triples meeting in a single point. -/

namespace SevenCoupons
noncomputable section
open Finset

def NoSingle (p : Law) : Prop :=
  ∀ x y, 0 < p x → 0 < p y → meet x y ≠ 1

theorem draw_no_single (p : Law) (hp : Distribution p) (he : cube p drawn = 1 / 3) :
    NoSingle p := by
  intro x y hx hy ha
  have h := (equality_draw p hp he).1 x y y hx hy hy
  have hc : common x y y = meet x y := by
    simp [common, meet, inter_assoc]
  unfold certD K at h
  rw [meet_self, hc, ha] at h
  exact strict_rows.2.2.ne' (by exact_mod_cast h)

theorem meet_singleton (x z : Triple) (ha : meet x z = 1)
    (i : Point) (hi : i ∈ x.val) (hz : i ∈ z.val) : x.val ∩ z.val = {i} := by
  have hs : {i} ⊆ x.val ∩ z.val := singleton_subset_iff.mpr (mem_inter.mpr ⟨hi, hz⟩)
  exact (eq_of_subset_of_card_le hs (by rw [card_singleton]; exact ha.le)).symm

theorem force_pair (p : Law) (hp : Distribution p) (he : cube p omitted = 3 / 4)
    (x y : Triple) (hx : 0 < p x) (hy : 0 < p y) (ha : meet x y = 1)
    (i j : Point) (hi : i ∈ x.val) (hi' : i ∉ y.val)
    (hj : j ∈ y.val) (hj' : j ∉ x.val) :
    ∃ z, 0 < p z ∧ meet x z = 1 ∧ meet y z = 2 ∧ i ∈ z.val ∧ j ∈ z.val := by
  obtain ⟨z,hz,hxz,hiz,hjz⟩ := extend_single p hp he x y hx hy ha i j hi hj'
  refine ⟨z, hz, hxz, ?_, hiz, hjz⟩
  have hu : 0 < meet y z := card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,hjz⟩⟩
  have hv : meet y z ≠ 3 := by
    intro h
    exact hi' ((full_meet y z).mp h ▸ hiz)
  have h₁ : meet y z ≠ 1 := by
    intro h
    have hc : common x z y = 0 := by
      unfold common
      rw [meet_singleton x z hxz i hi hiz]
      simp [hi']
    have hf := (equality_omit p hp he).1 x z y hx hz hy
    unfold certO K at hf
    rw [hxz, ha, meet_comm z y, h, hc] at hf
    exact strict_rows.1.ne' (by exact_mod_cast hf)
  have := meet_le y z
  omega

theorem outside_point (x y : Triple) (h : meet x y = 1) :
    ∃ i, i ∈ x.val ∧ i ∉ y.val := by
  have hc := card_sdiff_add_card_inter x.val y.val
  change (x.val \ y.val).card + meet x y = _ at hc
  rw [x.property,h] at hc
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (x.val \ y.val).card by omega)
  exact ⟨i, mem_sdiff.mp hi⟩

theorem omit_no_single (p : Law) (hp : Distribution p) (he : cube p omitted = 3 / 4) :
    NoSingle p := by
  intro x y hx hy ha
  have hb : meet y x = 1 := (meet_comm y x).trans ha
  obtain ⟨i,hi,hi'⟩ := outside_point x y ha
  obtain ⟨j,hj,hj'⟩ := outside_point y x hb
  obtain ⟨z,hz,hxz,_,hiz,hjz⟩ := force_pair p hp he x y hx hy ha i j hi hi' hj hj'
  obtain ⟨w,hw,_,hxw,hjw,hiw⟩ := force_pair p hp he y x hy hx hb j i hj hj' hi hi'
  have hij : i ≠ j := fun e => hi' (e.symm ▸ hj)
  have hlo : 2 ≤ meet z w := by
    have hs : ({i,j} : Finset Point) ⊆ z.val ∩ w.val :=
      insert_subset (mem_inter.mpr ⟨hiz,hiw⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hjz,hjw⟩))
    have := card_le_card hs
    rw [card_pair hij] at this
    exact this
  have hn : meet z w ≠ 3 := by
    intro heq
    rw [(full_meet z w).mp heq] at hxz
    omega
  have hzw : meet z w = 2 := by have := meet_le z w; omega
  have hc : common x z w = 1 := by
    unfold common
    rw [meet_singleton x z hxz i hi hiz]
    simp [hiw]
  have hf := (equality_omit p hp he).1 x z w hx hz hw
  unfold certO K at hf
  rw [hxz, hxw, hzw, hc] at hf
  exact strict_rows.2.1.ne' (by exact_mod_cast hf)

end
end SevenCoupons
