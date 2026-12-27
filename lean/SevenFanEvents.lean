import SevenFans

/-! A three-draw failure comes from just one side or from the central coupon. -/
namespace SevenCoupons
noncomputable section
open Finset

def together (g : Law) : Event := fun x y z => g x * g y * g z

theorem together_mean (p g : Law) : cube p (together g) = (avg p g)^3 := by
  unfold cube quad together
  simp only [avg_scale,avg_times]
  ring

theorem together_rule (P : Triple → Prop) [DecidablePred P] (x y z : Triple) :
    together (fun u => if P u then 1 else 0) x y z =
      if P x ∧ P y ∧ P z then 1 else 0 := by
  by_cases hx : P x <;> by_cases hy : P y <;> by_cases hz : P z <;>
    simp [together,hx,hy,hz]

theorem branch_rule (s : Finset Point) (x y z : Triple) :
    together (branch s) x y z = together (insidePart s) x y z * together atHub x y z := by
  unfold together branch
  ring

def coveredBy (s : Finset Point) (x y z : Triple) : Prop :=
  x.val ⊆ s ∧ y.val ⊆ s ∧ z.val ⊆ s

theorem fan_inter (x y z : Triple) (hx : 0 < fanLaw x) (hy : 0 < fanLaw y)
    (hz : 0 < fanLaw z) :
    common x y z ≠ 0 ↔ coveredBy west x y z ∨ coveredBy east x y z ∨
      (6 : Point) ∈ x.val ∧ (6 : Point) ∈ y.val ∧ (6 : Point) ∈ z.val := by
  constructor
  · intro hc
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨hix,hiy,hiz⟩ : i ∈ x.val ∧ i ∈ y.val ∧ i ∈ z.val := by
      simpa only [mem_inter,and_assoc] using hi
    by_cases h6 : i = 6
    · subst i; exact Or.inr (Or.inr ⟨hix,hiy,hiz⟩)
    by_cases hw : i ∈ west
    · have he : i ∉ east := by
        intro hit
        have h := mem_inter.mpr ⟨hw,hit⟩
        rw [show west ∩ east = {(6 : Point)} by decide,mem_singleton] at h
        exact h6 h
      have hw' (t : Triple) (ht : 0 < fanLaw t) (hi' : i ∈ t.val) : t.val ⊆ west :=
        (fan_location t ht).resolve_right fun h => he (h hi')
      exact Or.inl ⟨hw' x hx hix,hw' y hy hiy,hw' z hz hiz⟩
    · have he' (t : Triple) (ht : 0 < fanLaw t) (hi' : i ∈ t.val) : t.val ⊆ east :=
        (fan_location t ht).resolve_left fun h => hw (h hi')
      exact Or.inr (Or.inl ⟨he' x hx hix,he' y hy hiy,he' z hz hiz⟩)
  · have hh (a : Triple) (h : coveredBy (rest a) x y z) : common x y z ≠ 0 :=
      (complement_area a x y z ((rest_iff a x).mp h.1)
        ((rest_iff a y).mp h.2.1) ((rest_iff a z).mp h.2.2)).2.ne'
    rintro (hw|he|⟨hix,hiy,hiz⟩)
    · rw [show west = rest coreEast by decide] at hw
      exact hh _ hw
    · rw [show east = rest coreWest by decide] at he
      exact hh _ he
    · exact (card_pos.mpr ⟨6,mem_inter.mpr ⟨mem_inter.mpr ⟨hix,hiy⟩,hiz⟩⟩).ne'

def fanEvent : Event := fun x y z =>
  together (insidePart west) x y z + together (insidePart east) x y z + together atHub x y z -
    together (branch west) x y z - together (branch east) x y z

theorem fan_formula (x y z : Triple) (hx : 0 < fanLaw x) (hy : 0 < fanLaw y)
    (hz : 0 < fanLaw z) : 1 - omitted x y z = fanEvent x y z := by
  have hd : coveredBy west x y z → ¬coveredBy east x y z := by
    intro a b
    have h := card_le_card (subset_inter a.1 b.1)
    rw [x.property,show west ∩ east = {(6 : Point)} by decide,card_singleton] at h
    omega
  have hc := fan_inter x y z hx hy hz
  unfold coveredBy at hd hc
  unfold fanEvent omitted
  rw [branch_rule,branch_rule]
  unfold insidePart atHub has
  rw [together_rule,together_rule,together_rule]
  by_cases hw : x.val ⊆ west ∧ y.val ⊆ west ∧ z.val ⊆ west
  · have hm := hc.mpr (Or.inl hw)
    simp [hw,hd hw,hm]
  by_cases he : x.val ⊆ east ∧ y.val ⊆ east ∧ z.val ⊆ east
  · have hm := hc.mpr (Or.inr (Or.inl he))
    simp [hw,he,hm]
  have hh : common x y z ≠ 0 ↔ (6 : Point) ∈ x.val ∧ 6 ∈ y.val ∧ 6 ∈ z.val := by
    simpa only [hw,he,false_or] using hc
  simp only [hw,he,↓reduceIte,zero_add,zero_mul,sub_zero,← hh]
  by_cases h : common x y z = 0 <;> simp [h]

theorem fan_three : uncovered fanLaw 3 univ = 4099/16384 := by
  have hc := cube_active fanLaw (fun x y z => 1 - omitted x y z) fanEvent
    fan_valid fan_formula
  have h1 : cube fanLaw (fun x y z => 1 - omitted x y z) = 1 - cube fanLaw omitted := by
    simp only [cube,quad,avg_sub,avg_const fanLaw fan_valid.total]
  rw [third_failure fanLaw fan_valid,← h1,hc]
  obtain ⟨hw,he,hs,h₁,h₂⟩ := fan_parts
  have hc' : cube fanLaw fanEvent =
      cube fanLaw (together (insidePart west)) + cube fanLaw (together (insidePart east)) +
        cube fanLaw (together atHub) - cube fanLaw (together (branch west)) -
        cube fanLaw (together (branch east)) := by
    unfold fanEvent
    simp only [cube,quad,avg_sub,avg_add]
  rw [hc']
  norm_num only [together_mean,hw,he,hs,h₁,h₂]

end
end SevenCoupons
