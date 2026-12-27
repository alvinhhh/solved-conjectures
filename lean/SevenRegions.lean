import SevenTable
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Tauto

/-! Cardinalities for the seven points and the three selected triples. -/

namespace SevenCoupons

open Finset
abbrev Point := Fin 7
abbrev Triple := {s : Finset Point // s.card = 3}

def meet (x y : Triple) : ℕ := (x.val ∩ y.val).card

def common (x y z : Triple) : ℕ := (x.val ∩ y.val ∩ z.val).card

def joined (x y z : Triple) : ℕ := (x.val ∪ y.val ∪ z.val).card

theorem all_seven : (univ : Finset Point).card = 7 := by simp [Point]

theorem meet_le (x y : Triple) : meet x y ≤ 3 :=
  (card_le_card (inter_subset_left : x.val ∩ y.val ⊆ x.val)).trans_eq x.property

theorem meet_comm (x y : Triple) : meet x y = meet y x := by
  unfold meet
  rw [inter_comm]

theorem meet_self (x : Triple) : meet x x = 3 := by
  simp [meet, x.property]

theorem full_meet (x y : Triple) : meet x y = 3 ↔ x = y := by
  constructor
  · intro h
    have hx : x.val ∩ y.val = x.val :=
      eq_of_subset_of_card_le inter_subset_left (le_of_eq (x.property.trans h.symm))
    have hy : x.val ∩ y.val = y.val :=
      eq_of_subset_of_card_le inter_subset_right (le_of_eq (y.property.trans h.symm))
    exact Subtype.ext (hx.symm.trans hy)
  · rintro rfl
    exact meet_self _

theorem common_cycle (x y z : Triple) : common y z x = common x y z := by
  unfold common
  rw [inter_comm (y.val ∩ z.val), inter_assoc]

theorem common_symm (x y z : Triple) : common x z y = common x y z := by
  unfold common
  rw [inter_assoc, inter_comm z.val, ← inter_assoc]

theorem common_bounds (x y z : Triple) :
    common x y z ≤ meet x y ∧ meet x y + meet x z ≤ 3 + common x y z := by
  have hu : (x.val ∩ y.val ∪ x.val ∩ z.val).card ≤ 3 :=
    (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq x.property
  have hc := card_union_add_card_inter (x.val ∩ y.val) (x.val ∩ z.val)
  have hi : (x.val ∩ y.val) ∩ (x.val ∩ z.val) = x.val ∩ y.val ∩ z.val := by
    ext i
    simp only [mem_inter]
    tauto
  rw [hi] at hc
  exact ⟨card_le_card inter_subset_left, hc.symm.le.trans (Nat.add_le_add_right hu _)⟩

theorem joined_size (x y z : Triple) :
    joined x y z + meet x y + meet x z + meet y z = 9 + common x y z := by
  have hu := card_union_add_card_inter (x.val ∪ y.val) z.val
  rw [union_inter_distrib_right] at hu
  have hc := card_union_add_card_inter (x.val ∩ z.val) (y.val ∩ z.val)
  have hi : (x.val ∩ z.val) ∩ (y.val ∩ z.val) = x.val ∩ y.val ∩ z.val := by
    ext i
    simp only [mem_inter]
    tauto
  rw [hi] at hc
  have hp := card_union_add_card_inter x.val y.val
  rw [x.property, y.property] at hp
  rw [z.property] at hu
  unfold joined meet common
  omega

theorem possible (x y z : Triple) :
    regions (meet x y) (meet x z) (meet y z) (common x y z) := by
  have h₁ := common_bounds x y z
  have h₂ := common_bounds x z y
  rw [common_symm x y z] at h₂
  have h₃ := common_bounds y z x
  rw [common_cycle, meet_comm y x] at h₃
  have h₄ := common_bounds z x y
  rw [← common_cycle z x y, meet_comm z x, meet_comm z y] at h₄
  have hu : joined x y z ≤ 7 := (card_le_card (subset_univ _)).trans_eq all_seven
  have he := joined_size x y z
  unfold regions
  omega

theorem row_bounds (x y z : Triple) :
    0 ≤ omitRest (meet x y) (meet x z) (meet y z) (common x y z) ∧
    0 ≤ drawRest (meet x y) (meet x z) (meet y z) (common x y z) :=
  table _ _ _ _ (meet_le _ _) (meet_le _ _) (meet_le _ _) (possible x y z)

end SevenCoupons
