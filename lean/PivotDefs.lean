import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
Exact Shapley–Shubik probability of a pivot among the distinguished unit voters.
Marked voters are labelled by their positions in the list, even at equal weights.
-/
namespace GLT

/-- Sum over marked subsets. The arguments are the numbers before and after
the pivot and the total weight of the marked predecessors. -/
def subs : List ℕ → (ℕ → ℕ → ℕ → ℚ) → ℚ
  | [], f => f 0 0 0
  | a :: b, f => subs b (fun i j w => f i (j+1) w + f (i+1) j (w+a))

/-- Summing over orders with a fixed set of marked predecessors.
The variable u is one plus the number of preceding unit voters. -/
def term (m i j : ℕ) (u : ℤ) : ℚ :=
  if 0 < u ∧ u ≤ m then
    ((u.toNat.ascFactorial i : ℕ) : ℚ) * ((((m:ℤ)+1-u).toNat.ascFactorial j : ℕ) : ℚ) /
      (((m+1).ascFactorial (i+j) : ℕ) : ℚ)
  else 0

def score (b : List ℕ) (m : ℕ) (T : ℤ) : ℚ :=
  subs b (fun i j w => term m i j (T - w))

theorem subs_congr (b : List ℕ) {f g : ℕ → ℕ → ℕ → ℚ}
    (h : ∀ i j w, i + j = b.length → w ≤ b.sum → (j = 0 → w = b.sum) →
      f i j w = g i j w) : subs b f = subs b g := by
  induction b generalizing f g with
  | nil => exact h 0 0 0 rfl (by simp) (by simp)
  | cons a b ih =>
    rw [subs, subs]
    apply ih
    intro i j w hlen hw hlast
    simp only [List.length_cons, List.sum_cons] at h
    rw [h i (j+1) w (by omega) (by omega) (by omega),
      h (i+1) j (w+a) (by omega) (by omega) (by omega)]

theorem subs_add (b : List ℕ) (f g : ℕ → ℕ → ℕ → ℚ) :
    subs b (fun i j w => f i j w + g i j w) = subs b f + subs b g := by
  induction b generalizing f g with
  | nil => rfl
  | cons a b ih =>
    rw [subs, subs, subs, ← ih]
    apply subs_congr
    intros
    ring

theorem subs_mul (b : List ℕ) (c : ℚ) (f : ℕ → ℕ → ℕ → ℚ) :
    subs b (fun i j w => c * f i j w) = c * subs b f := by
  induction b generalizing f with
  | nil => rfl
  | cons a b ih =>
    rw [subs, subs, ← ih]
    apply subs_congr
    intros
    ring

theorem subs_mono (b : List ℕ) {f g : ℕ → ℕ → ℕ → ℚ}
    (h : ∀ i j w, i + j = b.length → w ≤ b.sum → (j = 0 → w = b.sum) →
      f i j w ≤ g i j w) : subs b f ≤ subs b g := by
  induction b generalizing f g with
  | nil => exact h 0 0 0 rfl (by simp) (by simp)
  | cons a b ih =>
    rw [subs, subs]
    apply ih
    intro i j w hlen hw hlast
    simp only [List.length_cons, List.sum_cons] at h
    exact add_le_add (h i (j+1) w (by omega) (by omega) (by omega))
      (h (i+1) j (w+a) (by omega) (by omega) (by omega))

theorem term_nonneg (m i j : ℕ) (u : ℤ) : 0 ≤ term m i j u := by
  unfold term
  split
  · positivity
  · exact le_rfl

end GLT
