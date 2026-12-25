import ThetaIntervals
import Mathlib.Logic.Function.Basic

/-! A word that is not fixed has at most one bordered decomposition with fixed center. -/
namespace ThetaWords

variable {α : Type*} {τ : α → α} {w : ℕ → α} {n i j : ℕ}

/-- Two decompositions with borders of different lengths make the longer border fixed. -/
theorem middle_border_mirror (hi : Middle τ w n i) (hj : Middle τ w n j) (hij : i < j) :
    ∀ k x : ℕ, x + k + 1 = j → w x = τ (w k) := by
  have hjn := hj.size
  have hper : ∀ y : ℕ, y < i → w y = w (y + (j - i)) := by
    intro y hy
    have h1 := hi.border y (Nat.zero_le _) (by omega)
    have h2 := hj.border (y + (j - i)) (Nat.zero_le _) (by omega)
    have he : y + (j - i) + (n - j) = y + (n - i) := by omega
    rw [he] at h2
    exact h1.trans h2.symm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx
    by_cases hxi : x < i
    · have h1 := ih (k - (j - i)) (by omega) (x + (j - i)) (by omega)
      have h2 := hper (k - (j - i)) (by omega)
      have he : k - (j - i) + (j - i) = k := by omega
      rw [he] at h2
      rw [hper x hxi, h1, h2]
    · have h1 := hi.center x (by omega) (by omega)
      have h2 := hj.border k (Nat.zero_le _) (by omega)
      have he : n - i - 1 - x + i = k + (n - j) := by omega
      rw [he, ← h2] at h1
      exact h1

/-- Two decompositions with borders of different lengths make the whole word fixed. -/
theorem middle_lt_mirror (ht : Function.Involutive τ) (hi : Middle τ w n i)
    (hj : Middle τ w n j) (hij : i < j) : Mirror τ w 0 n := by
  have hjn := hj.size
  have hleft : ∀ x : ℕ, x < j → w x = τ (w (n - 1 - x)) := by
    intro x hx
    have h1 := middle_border_mirror hi hj hij (j - 1 - x) x (by omega)
    have h2 := hj.border (j - 1 - x) (Nat.zero_le _) (by omega)
    have he : j - 1 - x + (n - j) = n - 1 - x := by omega
    rw [he] at h2
    rw [h1, h2]
  intro x _ hxn
  rw [Nat.add_zero]
  by_cases hxj : x < j
  · exact hleft x hxj
  · by_cases hxr : x < n - j
    · have h1 := hj.center x (by omega) hxr
      have he : n - j - 1 - x + j = n - 1 - x := by omega
      rw [he] at h1
      exact h1
    · have h1 := hleft (n - 1 - x) (by omega)
      have he : n - 1 - (n - 1 - x) = x := by omega
      rw [he] at h1
      rw [h1, ht (w x)]

/-- The border length is unique when the whole word is not fixed. -/
theorem middle_unique (ht : Function.Involutive τ) (hw : ¬Mirror τ w 0 n)
    (hi : Middle τ w n i) (hj : Middle τ w n j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (hw (middle_lt_mirror ht hi hj h)).elim
  · exact h
  · exact (hw (middle_lt_mirror ht hj hi h)).elim

end ThetaWords

#print axioms ThetaWords.middle_border_mirror
#print axioms ThetaWords.middle_lt_mirror
#print axioms ThetaWords.middle_unique
