import Counts
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset
namespace TernaryWitness

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

noncomputable def loss (A B : Finset V) : ℝ :=
  ∑ v ∈ A, ((B.filter fun x => x + v ∉ B).card : ℝ)

theorem triples_add_loss (A B : Finset V) :
    (triples A B : ℝ) + loss A B = (A.card : ℝ) * B.card := by
  unfold triples loss
  rw [Nat.cast_sum, ← sum_add_distrib]
  calc
    _ = ∑ _v ∈ A, (B.card : ℝ) := by
      apply sum_congr rfl
      intro v _
      rw [← Nat.cast_add, nB, card_filter_add_card_filter_not]
    _ = _ := by simp

def E (l t : ℕ) := (t % l) * (l - t % l)

def U (l t : ℕ) :=
  let r := t % (3*l)
  min l (min r (3*l-r))

theorem residue_loss {l s t : ℕ} (hl : 0 < l) (hs : l ≤ s) (hs' : s ≤ 3*l) :
    let r := t % (3*l)
    (s : ℝ)*r - (r : ℝ)^2 + ((3*l-s : ℕ) : ℝ) * (max (r-l) (2*r-3*l) : ℕ) =
      (E l t : ℝ) + ((s-l : ℕ) : ℝ) * U l t := by
  let r := t % (3*l)
  have hr : r < 3*l := Nat.mod_lt _ (by omega)
  have hm : t % l = r % l := (Nat.mod_mod_of_dvd t (show l ∣ 3*l from dvd_mul_left _ _)).symm
  change (s : ℝ)*r - (r : ℝ)^2 + ((3*l-s : ℕ) : ℝ) * (max (r-l) (2*r-3*l) : ℕ) =
    (E l t : ℝ) + ((s-l : ℕ) : ℝ) * (min l (min r (3*l-r)) : ℕ)
  rw [E, hm, Nat.cast_sub hs, Nat.cast_sub hs']
  by_cases h : r < l
  · rw [Nat.mod_eq_of_lt h, show max (r-l) (2*r-3*l) = 0 by omega,
      show min l (min r (3*l-r)) = r by omega, Nat.cast_mul r, Nat.cast_sub h.le]
    push_cast
    ring
  by_cases h' : r < 2*l
  · rw [Nat.mod_eq_sub_mod (show r ≥ l by omega), Nat.mod_eq_of_lt (show r-l < l by omega),
      show max (r-l) (2*r-3*l) = r-l by omega,
      show min l (min r (3*l-r)) = l by omega, Nat.cast_mul (r-l),
      Nat.cast_sub (show r-l ≤ l by omega), Nat.cast_sub (show l ≤ r by omega)]
    push_cast
    ring
  rw [Nat.mod_eq_sub_mod (show r ≥ l by omega), Nat.mod_eq_sub_mod (show r-l ≥ l by omega),
    Nat.mod_eq_of_lt (show r-l-l < l by omega),
    show max (r-l) (2*r-3*l) = 2*r-3*l by omega,
    show min l (min r (3*l-r)) = 3*l-r by omega, Nat.cast_mul (r-l-l),
    Nat.cast_sub (show r-l-l ≤ l by omega), Nat.cast_sub (show l ≤ r-l by omega),
    Nat.cast_sub (show l ≤ r by omega), Nat.cast_sub (show 3*l ≤ 2*r by omega),
    Nat.cast_sub hr.le]
  push_cast
  ring

end TernaryWitness
