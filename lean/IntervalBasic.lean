import NormChain

/-! Prefix masses of factorizations, including the coordinate at the given index. -/
namespace InfinityGap
open Finset

def prefixMass (w z : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range (k+1), w i * z i

def BoundedBy (z : ℕ → ℕ) (k p : ℕ) : Prop := ∀ j ≤ k, z j ≤ p

def Peak (z : ℕ → ℕ) (k p : ℕ) : Prop :=
  BoundedBy z k p ∧ ∃ i ≤ k, z i = p

def FiberLength (w : ℕ → ℕ) (k x p : ℕ) : Prop :=
  ∃ z : ℕ → ℕ, prefixMass w z k = x ∧ Peak z k p

/-- Moving through the cut after j changes the prefix mass by a multiple of wⱼbⱼ. -/
def Cuts (w b : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ k ≤ m, ∀ j < k, ∀ u v, prefixMass w u k = prefixMass w v k →
    Nat.ModEq (w j * b j) (prefixMass w u j) (prefixMass w v j)

theorem prefix_zero (w z : ℕ → ℕ) : prefixMass w z 0 = w 0 * z 0 := by
  simp [prefixMass]

theorem prefix_succ (w z : ℕ → ℕ) (i : ℕ) :
    prefixMass w z (i+1) = prefixMass w z i + w (i+1) * z (i+1) :=
  sum_range_succ _ _

theorem prefix_term {w z : ℕ → ℕ} {i k : ℕ} (h : i ≤ k) :
    w i * z i ≤ prefixMass w z k :=
  single_le_sum (f := fun j => w j * z j) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le h))

end InfinityGap
