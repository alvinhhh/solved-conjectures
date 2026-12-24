import IrrModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! Arithmetic translating a degree-class cut into a loss-sequence bound. -/
namespace Irr
open Finset Deficit

namespace IrrLosses

private theorem mass_append (a b : List ℕ) : mass (a ++ b) = mass a + mass b := by
  induction a with
  | nil => simp [mass]
  | cons x a ih => simp only [List.cons_append, mass, ih]; ring

private theorem squares_append (a b : List ℕ) :
    squares (a ++ b) = squares a + squares b := by
  induction a with
  | nil => simp [squares]
  | cons x a ih => simp only [List.cons_append, squares, ih]; ring

private theorem weight_snoc (a : List ℕ) (x : ℕ) :
    weight (a ++ [x]) = weight a + ((a.length : ℤ) + 1) * x := by
  induction a with
  | nil => simp [weight, mass]
  | cons y a ih =>
    simp only [List.cons_append, weight, ih, mass_append, mass, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

private theorem mass_range (u : ℕ → ℕ) (k : ℕ) :
    mass ((List.range k).map u) = ∑ j ∈ range k, (u j : ℤ) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [List.range_succ, List.map_append, mass_append, ih, sum_range_succ]
    simp [mass]

private theorem squares_range (u : ℕ → ℕ) (k : ℕ) :
    squares ((List.range k).map u) = ∑ j ∈ range k, (u j : ℤ)^2 := by
  induction k with
  | zero => simp [squares]
  | succ k ih =>
    rw [List.range_succ, List.map_append, squares_append, ih, sum_range_succ]
    simp [squares]

private theorem weight_range (u : ℕ → ℕ) (k : ℕ) :
    weight ((List.range k).map u) = ∑ j ∈ range k, ((j : ℤ) + 1) * (u j : ℤ) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, weight_snoc, ih, sum_range_succ,
      List.length_map, List.length_range]

theorem twice_choose_two (l : ℕ) :
    2 * ((l+1).choose 2 : ℤ) = ((l : ℤ) + 1) * l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.choose_succ_succ' (l+1) 1, Nat.choose_one_right]
    push_cast
    linear_combination ih

theorem sum_two (l : ℕ) :
    ∑ j ∈ range l, ((l : ℤ) - j) = ((l+1).choose 2 : ℤ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ', Nat.choose_succ_succ' (l+1) 1, Nat.choose_one_right]
    have e : ∑ j ∈ range l, (((l+1 : ℕ) : ℤ) - ((j+1 : ℕ) : ℤ)) =
        ∑ j ∈ range l, ((l : ℤ) - j) :=
      sum_congr rfl fun j _ => by push_cast; ring
    rw [e, ih]
    push_cast
    ring

theorem sum_three (l : ℕ) :
    ∑ j ∈ range l, ((l : ℤ) - 1 - j) * ((l : ℤ) - j) = 2 * ((l+1).choose 3 : ℤ) := by
  induction l with
  | zero =>
    simp only [range_zero, sum_empty]
    rfl
  | succ l ih =>
    rw [sum_range_succ', Nat.choose_succ_succ' (l+1) 2]
    have e : ∑ j ∈ range l, (((l+1 : ℕ) : ℤ) - 1 - ((j+1 : ℕ) : ℤ)) *
          (((l+1 : ℕ) : ℤ) - ((j+1 : ℕ) : ℤ)) =
        ∑ j ∈ range l, ((l : ℤ) - 1 - j) * ((l : ℤ) - j) :=
      sum_congr rfl fun j _ => by push_cast; ring
    rw [e, ih]
    push_cast
    linear_combination -twice_choose_two l

end IrrLosses

open IrrLosses in
theorem from_cut (l t D X : ℕ) (v : ℤ) (s : ℕ → ℕ) (h : l+1 = t+D)
    (hs : ∀ j < l, s j ≤ l-j)
    (hn : (l+1).choose 2 + t = X + ∑ j ∈ range l, s j)
    (hc : (X : ℤ) * ((l : ℤ)+1-X) + v ≤ ∑ j ∈ range l, ((l : ℤ)-j-s j) * (s j : ℤ)) :
    v ≤ F t D (losses l s) ∧
      l * (X : ℤ) + v + (∑ j ∈ range l, ((l : ℤ)-1-j) * (s j : ℤ)) =
        base l t + weight (losses l s) + v := by
  have cast_loss : ∀ j ∈ range l, ((l - j - s j : ℕ) : ℤ) = (l : ℤ) - j - s j := by
    intro j hj
    have hj' := mem_range.mp hj
    have := hs j hj'
    omega
  have hm : mass (losses l s) = ∑ j ∈ range l, ((l : ℤ) - j - s j) := by
    rw [losses, mass_range]
    exact sum_congr rfl cast_loss
  have hq : squares (losses l s) = ∑ j ∈ range l, ((l : ℤ) - j - s j)^2 := by
    rw [losses, squares_range]
    exact sum_congr rfl fun j hj => by rw [cast_loss j hj]
  have hw : weight (losses l s) = ∑ j ∈ range l, ((j : ℤ) + 1) * ((l : ℤ) - j - s j) := by
    rw [losses, weight_range]
    exact sum_congr rfl fun j hj => by rw [cast_loss j hj]
  have hX : (X : ℤ) = t + mass (losses l s) := by
    have hn' : ((l+1).choose 2 : ℤ) + t = X + ∑ j ∈ range l, (s j : ℤ) := by exact_mod_cast hn
    rw [hm, sum_sub_distrib, sum_two]
    linarith
  have hcut : ∑ j ∈ range l, ((l : ℤ)-j-s j) * (s j : ℤ) =
      ((l : ℤ) + 1) * mass (losses l s) - weight (losses l s) - squares (losses l s) := by
    rw [hm, hq, hw, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hsum : ∑ j ∈ range l, ((l : ℤ)-1-j) * (s j : ℤ) =
      2 * ((l+1).choose 3 : ℤ) - (l * mass (losses l s) - weight (losses l s)) := by
    rw [← sum_three, hm, hw, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hl : (l : ℤ) + 1 = t + D := by exact_mod_cast h
  constructor
  · rw [hcut] at hc
    have key : F t D (losses l s) = (X : ℤ)^2 - ((l : ℤ) + 1) * t
        - squares (losses l s) - weight (losses l s) := by
      rw [F, hX, hl]
    rw [key]
    have hm' : mass (losses l s) = (X : ℤ) - t := by linarith
    rw [hm'] at hc
    linarith
  · rw [hsum, base, hX]
    ring

end Irr

#print axioms Irr.IrrLosses.twice_choose_two
#print axioms Irr.IrrLosses.sum_two
#print axioms Irr.IrrLosses.sum_three
#print axioms Irr.from_cut
