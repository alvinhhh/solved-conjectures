import AnimalFrame
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Basic

/-! Exchanging either side of a reflected pair permutes all profiles with fixed area and span. -/

namespace DirectedAnimals.Quota

open Finset
open scoped Classical

def reflect (i : ℕ) : ℤ ≃ ℤ := Equiv.swap (-(i:ℤ)) ((i:ℤ)+1)
def flip (i : ℕ) (P : Pops) : Pops := fun y => P (reflect i y)

variable {P : Pops} {k i j n r : ℕ} {y : ℤ}

@[simp] theorem flip_flip (i : ℕ) (P : Pops) : flip i (flip i P) = P := by
  funext y
  simp [flip,reflect]

theorem reflect_mem (h : i ≤ k) :
    reflect i y ∈ frame k r ↔ y ∈ frame k r := by
  by_cases e : y = -(i:ℤ)
  · subst y; simp [reflect]; omega
  by_cases f : y = (i:ℤ)+1
  · subst y; simp [reflect]; omega
  rw [reflect,Equiv.swap_apply_of_ne_of_ne e f]

theorem flip_profile (h : i ≤ k) (u : P ∈ profiles (frame k r) n) :
    flip i P ∈ profiles (frame k r) n := by
  rw [mem_profiles] at u ⊢
  constructor
  · intro y
    exact (reflect_mem h).symm.trans (u.1 _)
  refine Eq.trans ?_ u.2
  exact Finset.sum_equiv (reflect i) (fun _ => (reflect_mem h).symm) fun _ _ => rfl

theorem sum_flip (h : i ≤ k) (f : Pops → ℤ) (n r : ℕ) :
    (∑ P ∈ profiles (frame k r) n, f (flip i P)) =
    ∑ P ∈ profiles (frame k r) n, f P := by
  exact Finset.sum_bij' (fun P _ => flip i P) (fun P _ => flip i P)
    (fun _ => flip_profile h) (fun _ => flip_profile h)
    (fun _ _ => flip_flip _ _) (fun _ _ => flip_flip _ _) (fun _ _ => rfl)

@[simp] theorem flip_same (P : Pops) (i : ℕ) :
    row (flip i P) i = (row P i).swap := by simp [flip,row,reflect]

theorem flip_other_row (P : Pops) (h : j ≠ i) : row (flip i P) j = row P j := by
  unfold row flip reflect
  rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem flip_after (P : Pops) (h : i ≤ k) (j : ℕ) :
    after (flip i P) k j = after P k j := by
  unfold after flip reflect
  rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem flip_beyond (d : ℕ) (P : Pops) (h : i ≤ k) (r : ℕ) :
    beyond d (flip i P) k r = beyond d P k r := by
  simp only [beyond,flip_after P h]

theorem flip_terminal (d : ℕ) (P : Pops) (h : i < k) (r : ℕ) :
    terminal d (flip i P) k r = terminal d P k r := by
  rw [terminal,flip_other_row P h.ne',flip_after P h.le,flip_beyond d P h.le,terminal]

theorem flip_suffix (d : ℕ) (P : Pops) (i k : ℕ) :
    (∏ j ∈ Ico (i+1) k, across d (flip i P) j) =
    ∏ j ∈ Ico (i+1) k, across d P j := by
  refine prod_congr rfl ?_
  intro j hj
  rw [mem_Ico] at hj
  rw [across,flip_other_row P (show j ≠ i by omega),
    flip_other_row P (show j+1 ≠ i by omega),across]

end DirectedAnimals.Quota
