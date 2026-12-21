import AnimalThreshold

/-! The first strict increase is one at the boundary and d(d−1) at an interior step for d at least two. -/

namespace DirectedAnimals.Quota

open Finset
open scoped Classical

variable {d k i r : ℕ}

@[simp] theorem one_way (d x : ℕ) : ways d d x = 1 := by
  simp [ways_value (le_refl d)]

@[simp] theorem one_extra (d x : ℕ) : ways d (d+1) x = x+1 := by
  rw [ways_value (by omega : d ≤ d+1),show d+1-d=1 by omega,Nat.add_comm,
      ← Nat.choose_symm_of_eq_add (by omega : x+1=1+x),Nat.choose_one_right]

theorem start_inside (d : ℕ) : start d (interior d) = (d : ℤ) := by
  simp [start,interior]

theorem start_outside (hd : 0 < d) : start d (boundary d) = 1 := by
  by_cases e : d = 1
  · subst d; decide
  have h : max 2 d = d := by omega
  simp [boundary,start,h,too_few (show 1 < d by omega) hd]

theorem ordinary_minor (d : ℕ) :
    minor d (interior d) (interior d) = 1 := by
  simp [minor,pair,interior]

theorem end_minor (d : ℕ) :
    minor d (interior d) (boundary d) = (max 2 d : ℕ) - (1 : ℤ) := by
  simp [minor,pair,interior,boundary]
  omega

theorem inside_front (d k r : ℕ) (b : i < k) :
    front d (exampleAt d k r 0) i = d := by
  induction i with
  | zero => rw [front_zero,example_inside d r 0 b,start_inside]
  | succ i ih =>
    rw [front_succ,ih (by omega),example_inside d r 0 (show i < k by omega),
      example_inside d r 0 b,ordinary_minor,mul_one]

theorem boundary_front (hd : 0 < d) (k r : ℕ) :
    front d (exampleAt d k r 0) k =
      (if k = 0 ∨ d = 1 then 1 else (d : ℤ)*(d-1)) := by
  cases k with
  | zero => simp [example_outside,start_outside hd]
  | succ k =>
    rw [front_succ,inside_front d (k+1) r (Nat.lt_succ_self _),
        example_inside d r 0 (Nat.lt_succ_self k),example_outside,end_minor]
    by_cases h : d = 1
    · simp [h]
    simp [h,max_eq_right (show 2 ≤ d by omega)]

theorem example_finish (hd : 0 < d) (k r : ℕ) :
    finish d (boundary d) (after (exampleAt d k r 0) k 0) = 1 := by
  by_cases h : d = 1
  · subst d
    cases r with
    | zero => rw [example_end]; decide
    | succ r => rw [example_tail 1 k 0 (Nat.succ_pos r)]; decide
  have t := after_pos (example_occupied hd k r 0) (Nat.zero_le r)
  simp [finish,boundary,max_eq_right (show 2 ≤ d by omega),
        too_few (show 1 < d by omega) t]

theorem example_beyond (d k r : ℕ) :
    beyond d (exampleAt d k r 0) k r = 1 := by
  refine prod_eq_one ?_
  intro j hj
  rw [example_tail d k 0 (mem_range.mp hj),one_way,Int.natCast_one]

theorem first_difference (hd : 0 < d) (k r : ℕ) :
    let n := threshold d k r
    Nat.card (Fixed d n (frame k r) 1) =
      Nat.card (Fixed d n (frame k r) 0) + (if k = 0 ∨ d = 1 then 1 else d*(d-1)) := by
  let P := exampleAt d k r 0
  have m : P ∈ profiles (frame k r) (threshold d k r) := by
    simpa [P] using example_profile hd k r 0
  have e := sorted_difference hd (threshold d k r) k r
  rw [sum_eq_single_of_mem P m (fun a ha h => by_contra fun nz => h (first_unique hd ha nz)),
    kept,ite_eq_left (example_sorted d k r 0)] at e
  unfold P at e
  rw [gain,boundary_front hd,example_outside,example_finish hd,example_beyond,mul_one,mul_one] at e
  dsimp only
  have h : ((d*(d-1) : ℕ) : ℤ) = (d : ℤ) * (d-1) := by
    rw [Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one]
  split_ifs at * <;> omega

end DirectedAnimals.Quota
