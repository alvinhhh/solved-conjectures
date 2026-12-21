import AnimalWitness

/-! The exact threshold for a strict increase between two successive possible sources. -/

namespace DirectedAnimals.Quota

open Finset
open scoped Classical

variable {d k r i n : ℕ} {P : Pops}

theorem kept_nonneg (hd : 0 < d) (h : P ∈ profiles (frame k r) n) :
    0 ≤ kept d k r (k+1) P := by
  unfold kept
  split
  · exact (gain_ok hd (mem_profiles.mp h).1).1
  · exact le_rfl

theorem least_profile (hd : 0 < d) (h : P ∈ profiles (frame k r) n)
    (nz : kept d k r (k+1) P ≠ 0) : ∀ y ∈ frame k r, exampleAt d k r 0 y ≤ P y := by
  have a := (mem_profiles.mp h).1
  have o : sorted P (k+1) := by
    by_contra g
    simp [kept,g] at nz
  rw [kept,ite_eq_left o] at nz
  have t := gain_ok hd a
  have u := t.2.mp (lt_of_le_of_ne t.1 (Ne.symm nz))
  have inner (j : ℕ) (hj : j < k) :
      d ≤ P (-(j:ℤ)) ∧ d+1 ≤ P ((j:ℤ)+1) := by
    have z := u.1 j hj
    rw [passes,orient,ite_eq_left (o j (by omega)).le] at z
    unfold row at z
    dsimp at z
    omega
  intro y hy
  have hp := (a y).mp hy
  unfold exampleAt
  rw [ite_eq_left hy]
  rw [mem_frame] at hy
  split
  · exact hp
  split
  · have g := (inner (-y).toNat (by omega)).1
    rw [show -((-y).toNat : ℤ) = y by omega] at g
    exact g
  split
  · have g := (inner (y-1).toNat (by omega)).2
    rw [show ((y-1).toNat : ℤ)+1 = y by omega] at g
    exact g
  split
  · have g := u.2.1
    have f := (row_pos a (le_refl k)).1
    rw [ends,orient,ite_eq_left (o k (by omega)).le] at g
    unfold row at g f
    dsimp at g f
    subst y
    omega
  split
  · have g := u.2.2 (y-k-2).toNat (by omega)
    unfold after at g
    rw [show (k:ℤ)+2+((y-k-2).toNat : ℤ) = y by omega] at g
    exact g
  omega

theorem first_unique (hd : 0 < d) (h : P ∈ profiles (frame k r) (threshold d k r))
    (nz : kept d k r (k+1) P ≠ 0) : P = exampleAt d k r 0 := by
  have m := least_profile hd h nz
  have f := (mem_profiles.mp h)
  funext y
  by_cases e : y ∈ frame k r
  · have eq : ∑ j ∈ frame k r, exampleAt d k r 0 j = ∑ j ∈ frame k r, P j := by
      rw [example_area hd,f.2,add_zero]
    exact ((sum_eq_sum_iff_of_le m).mp eq y e).symm
  have p : P y = 0 := Nat.eq_zero_of_not_pos (fun b => e ((f.1 y).mpr b))
  simp [exampleAt,p,e]

theorem below (hd : 0 < d) (h : n < threshold d k r) :
    Nat.card (Fixed d n (frame k r) 0) = Nat.card (Fixed d n (frame k r) 1) := by
  have z : (∑ P ∈ profiles (frame k r) n, kept d k r (k+1) P) = 0 := by
    apply sum_eq_zero
    intro P hp
    by_contra nz
    have le := sum_le_sum (least_profile hd hp nz)
    rw [example_area hd,(mem_profiles.mp hp).2] at le
    omega
  have e := sorted_difference hd n k r
  omega

theorem above (hd : 0 < d) (h : threshold d k r ≤ n) :
    Nat.card (Fixed d n (frame k r) 0) < Nat.card (Fixed d n (frame k r) 1) := by
  let e := n - threshold d k r
  have a : exampleAt d k r e ∈ profiles (frame k r) n := by
    have b := example_profile hd k r e
    rwa [show threshold d k r + e = n by unfold e; omega] at b
  have m := single_le_sum (fun P v => kept_nonneg hd v) a
  have b := (example_positive hd k r e).trans_le m
  rw [← sorted_difference hd] at b
  omega

/-- The two counts concern finite sets of sites with identical area and width.
The source has k or k+1 rows below it. The span is 2k+r+2. -/
theorem source_threshold (hd : 0 < d) (k r n : ℕ) :
    let A := Nat.card (Fixed d n (frame k r) 0)
    let B := Nat.card (Fixed d n (frame k r) 1)
    (A = B ↔ n < threshold d k r) ∧ (A < B ↔ threshold d k r ≤ n) := by
  dsimp only
  rcases lt_or_ge n (threshold d k r) with h|h
  · have := below hd h
    omega
  have := above hd h
  omega

end DirectedAnimals.Quota
