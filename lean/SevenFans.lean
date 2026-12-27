import SevenSurvival
import Mathlib.Tactic.FinCases

/-! Eight atoms on two intersecting four-point sets. Coupon 6 is the common point. -/
namespace SevenCoupons
noncomputable section
open Finset

def west : Finset Point := {0,1,2,6}
def east : Finset Point := {3,4,5,6}

def coreWest : Triple := ⟨{0,1,2}, by decide⟩
def coreEast : Triple := ⟨{3,4,5}, by decide⟩
def westOne : Triple := ⟨{0,1,6}, by decide⟩
def westTwo : Triple := ⟨{0,2,6}, by decide⟩
def westThree : Triple := ⟨{1,2,6}, by decide⟩
def eastOne : Triple := ⟨{3,4,6}, by decide⟩
def eastTwo : Triple := ⟨{3,5,6}, by decide⟩
def eastThree : Triple := ⟨{4,5,6}, by decide⟩

def fanLaw : Law := fun y =>
    (45/96) * mass coreWest y +
    (45/96) * mass coreEast y +
    (1/96) * mass westOne y +
    (1/96) * mass westTwo y +
    (1/96) * mass westThree y +
    (1/96) * mass eastOne y +
    (1/96) * mass eastTwo y +
    (1/96) * mass eastThree y

theorem fan_integral (f : Law) :
    avg fanLaw f =
      (45/96) * f coreWest +
      (45/96) * f coreEast +
      (1/96) * f westOne +
      (1/96) * f westTwo +
      (1/96) * f westThree +
      (1/96) * f eastOne +
      (1/96) * f eastTwo +
      (1/96) * f eastThree := by
  unfold fanLaw avg
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  simp [mass]

theorem fan_valid : Distribution fanLaw := by
  constructor
  · intro y
    have hm (x : Triple) : 0 ≤ mass x y := by unfold mass; split <;> norm_num
    unfold fanLaw
    repeat' first | apply add_nonneg | apply mul_nonneg | exact hm _ | norm_num
  · have hh := fan_integral (fun _ => 1)
    norm_num [avg] at hh
    exact hh

theorem fan_misses (i : Point) : missed fanLaw i ≤ 47/96 := by
  rw [missed,fan_integral]
  fin_cases i <;> norm_num [has,coreWest,coreEast,westOne,westTwo,westThree,eastOne,eastTwo,eastThree]

def insidePart (s : Finset Point) (x : Triple) : ℝ := if x.val ⊆ s then 1 else 0

def atHub (x : Triple) : ℝ := has x 6

def branch (s : Finset Point) (x : Triple) : ℝ := insidePart s x * atHub x

theorem fan_parts :
    avg fanLaw (insidePart west) = 1/2 ∧ avg fanLaw (insidePart east) = 1/2 ∧
    avg fanLaw atHub = 1/16 ∧ avg fanLaw (branch west) = 1/32 ∧
    avg fanLaw (branch east) = 1/32 := by
  simp only [fan_integral]
  norm_num [insidePart,atHub,has,branch,west,east,insert_subset_iff,
    coreWest,coreEast,westOne,westTwo,westThree,eastOne,eastTwo,eastThree]

theorem fan_location (x : Triple) (hx : 0 < fanLaw x) : x.val ⊆ west ∨ x.val ⊆ east := by
  by_contra hn
  have h : ∀ y : Triple, y.val ⊆ west ∨ y.val ⊆ east → mass y x = 0 := by
    intro y hy
    unfold mass
    have he : y ≠ x := by rintro rfl; exact hn hy
    rw [ite_eq_right he]
  unfold fanLaw at hx
  rw [h coreWest (by decide),
    h coreEast (by decide),
    h westOne (by decide),
    h westTwo (by decide),
    h westThree (by decide),
    h eastOne (by decide),
    h eastTwo (by decide),
    h eastThree (by decide)] at hx
  norm_num at hx

end
end SevenCoupons
