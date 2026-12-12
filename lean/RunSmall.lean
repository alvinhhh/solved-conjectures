import RunCosts
import RunWindowEstimate

/-! The strict finite cases below the polynomial tail. -/
namespace RunLength

private theorem small_bound : ∀ i : Fin 33, 0 < i.val → i.val ≠ 2 → i.val ≠ 4 →
    20 * (markCost i.val + overflowCost i.val) + windowCap i.val < 10 * i.val ^ 2 := by
  decide +kernel

theorem short_cost {n : ℕ} (hn : 0 < n) (hs : n < 33) (h₂ : n ≠ 2) (h₄ : n ≠ 4) :
    2 * (markCost n + overflowCost n + windowsBound n) < n ^ 2 := by
  have h : 20 * (markCost n + overflowCost n) + windowCap n < 10 * n ^ 2 :=
    small_bound ⟨n, hs⟩ hn h₂ h₄
  have := window_estimate n
  omega

end RunLength
