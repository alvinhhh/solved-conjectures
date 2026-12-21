import AnimalSorted

/-! The smallest sorted profile giving a strict increase and its extensions by any number of sites. -/

namespace DirectedAnimals.Quota

open Finset
open scoped Classical

def boundary (d : ℕ) : Duo := (1,max 2 d)
def interior (d : ℕ) : Duo := (d,d+1)

/-- The extra e sites all go to the last unpaired row. -/
def exampleAt (d k r e : ℕ) : Pops := fun y =>
  if y ∈ frame k r then
    if y = -(k:ℤ) then 1
    else if y ≤ 0 then d
    else if y ≤ k then d+1
    else if y = (k:ℤ)+1 then max 2 d
    else if y < (k:ℤ)+2+r then d
    else 1+e
  else 0

def threshold (d k r : ℕ) := d*(2*k+r+1) + 2 + k + (if d=1 then 1 else 0)

variable {d k r i n : ℕ} {P : Pops}

theorem example_inside (d r e : ℕ) (h : i < k) :
    row (exampleAt d k r e) i = interior d := by
  unfold row exampleAt interior
  simp only [mem_frame]
  split_ifs <;> first | rfl | omega

theorem example_outside (d k r e : ℕ) :
    row (exampleAt d k r e) k = boundary d := by
  unfold row exampleAt boundary
  simp only [mem_frame]
  split_ifs <;> first | rfl | omega

theorem example_tail (d k e : ℕ) (h : i < r) :
    after (exampleAt d k r e) k i = d := by
  unfold after exampleAt
  simp only [mem_frame]
  split_ifs <;> omega

theorem example_end (d k r e : ℕ) :
    after (exampleAt d k r e) k r = 1+e := by
  unfold after exampleAt
  simp only [mem_frame]
  split_ifs <;> omega

theorem example_occupied (hd : 0 < d) (k r e : ℕ) :
    occupied (exampleAt d k r e) (frame k r) := by
  intro y
  unfold exampleAt
  simp only [mem_frame]
  split_ifs <;> omega

theorem example_area (hd : 0 < d) (k r e : ℕ) :
    ∑ y ∈ frame k r, exampleAt d k r e y = threshold d k r + e := by
  let P := exampleAt d k r e
  have h : (∑ i ∈ range k, ((row P i).1+(row P i).2)) = k*(d+(d+1)) := by
    rw [← Nat.nsmul_eq_mul,← card_range k,← sum_const,card_range]
    apply sum_congr rfl
    intro i hi
    rw [show row P i = interior d from example_inside d r e (mem_range.mp hi)]
    rfl
  have g : (∑ i ∈ range r, after P k i) = r*d := by
    rw [← Nat.nsmul_eq_mul,← card_range r,← sum_const,card_range]
    exact sum_congr rfl fun _ hi => example_tail d k e (mem_range.mp hi)
  rw [pop_frame,sum_range_succ,sum_range_succ (after _ k) r,h,g,
      example_outside,example_end]
  have a : max 2 d = d + (if d=1 then 1 else 0) := by split <;> omega
  unfold threshold boundary
  dsimp
  rw [a]
  ring

theorem example_profile (hd : 0 < d) (k r e : ℕ) :
    exampleAt d k r e ∈ profiles (frame k r) (threshold d k r + e) :=
  mem_profiles.mpr ⟨example_occupied hd _ _ _,example_area hd _ _ _⟩

theorem example_sorted (d k r e : ℕ) : sorted (exampleAt d k r e) (k+1) := by
  intro i hi
  rcases eq_or_lt_of_le (show i ≤ k by omega) with f|f
  · subst i
    rw [example_outside]
    unfold boundary
    dsimp
    omega
  rw [example_inside d r e f]
  exact Nat.lt_succ_self _

theorem example_success (d k r e : ℕ) : succeeds d (exampleAt d k r e) k r := by
  refine ⟨?_,?_,fun j hj => le_of_eq (example_tail d k e hj).symm⟩
  · intro i hi
    rw [example_inside d r e hi]
    simp [interior,passes,orient]
  rw [example_outside]
  unfold boundary ends orient
  dsimp
  split <;> omega

theorem example_positive (hd : 0 < d) (k r e : ℕ) :
    0 < kept d k r (k+1) (exampleAt d k r e) := by
  rw [kept,ite_eq_left (example_sorted d k r e)]
  exact (gain_ok hd (example_occupied hd _ _ _)).2.mpr (example_success ..)

end DirectedAnimals.Quota
