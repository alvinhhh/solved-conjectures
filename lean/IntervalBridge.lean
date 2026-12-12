import IntervalBasic
import Mathlib.Data.Fintype.BigOperators

/-! Separate coordinate zero from the remaining m coordinates of a prefix. -/
namespace InfinityGap
open Finset

private def rest (m : ℕ) (z : ℕ → ℕ) (i : Fin m) := z (i.val+1)

private theorem split_mass (w z : ℕ → ℕ) (m : ℕ) :
    prefixMass w z m = w 0 * z 0 + mass (rest m w) (rest m z) := by
  rw [prefixMass, sum_range_succ', Nat.add_comm]
  exact congrArg (w 0 * z 0 + ·)
    (Fin.sum_univ_eq_sum_range (fun i => w (i+1) * z (i+1)) m).symm

private theorem split_peak (z : ℕ → ℕ) (m p : ℕ) :
    Peak z m p ↔ z 0 ≤ p ∧ (∀ i, rest m z i ≤ p) ∧
      (z 0 = p ∨ ∃ i, rest m z i = p) := by
  constructor
  · rintro ⟨hb, i, hi, he⟩
    refine ⟨hb 0 (Nat.zero_le m), fun k => hb (k.val+1) k.isLt, ?_⟩
    cases i with
    | zero => exact Or.inl he
    | succ i => exact Or.inr ⟨⟨i, hi⟩, he⟩
  · rintro ⟨h₀, hb, he⟩
    constructor
    · intro i hi
      cases i with
      | zero => exact h₀
      | succ i => exact hb ⟨i, hi⟩
    · rcases he with h | ⟨i, h⟩
      · exact ⟨0, Nat.zero_le m, h⟩
      · exact ⟨i.val+1, i.isLt, h⟩

private def assemble {m : ℕ} (u : ℕ) (z : Fin m → ℕ) : ℕ → ℕ
  | 0 => u
  | i+1 => if hi : i < m then z ⟨i, hi⟩ else 0

theorem lengths_iff (w : ℕ → ℕ) (m x p : ℕ) :
    FiberLength w m x p ↔ HasLength (w 0) (fun i : Fin m => w (i.val+1)) x p := by
  constructor
  · rintro ⟨z, hx, hp⟩
    rw [split_mass] at hx
    exact ⟨z 0, rest m z, hx, (split_peak z m p).mp hp⟩
  · rintro ⟨u, z, hx, hp⟩
    have hz : rest m (assemble u z) = z := by
      funext i
      simp [rest, assemble, i.isLt]
    refine ⟨assemble u z, ?_⟩
    rw [split_mass, split_peak, hz]
    exact ⟨hx, hp⟩

end InfinityGap
