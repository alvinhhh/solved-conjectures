import NormNodes
import NormLower
import NormUpper
import Mathlib.Data.Set.Finite.Basic

/-! Exactly which gaps occur infinitely often on a compound sequence. -/
namespace InfinityGap
variable {a b : ℕ → ℕ} {m d : ℕ}

theorem initial (h : Compound a b m) (hm : 0 < m) (hd : 0 < d) (hle : d ≤ b 0) :
    Recurs (node a b m 0) (tail a b m) d := by
  let i : Fin m := ⟨0, hm⟩
  have hb : node a b m 0 < tail a b m i := node_lt h Nat.zero_lt_one hm
  have hmin (j : Fin m) : tail a b m i ≤ tail a b m j := by
    change node a b m 1 ≤ node a b m (j.val+1)
    rcases Nat.eq_zero_or_pos j.val with h0|h0
    · rw [h0]
    exact (node_lt h (by omega) j.isLt).le
  exact lower (node_pos h (Nat.zero_le _)) i hb hmin
    (tail_dvd b a m) (head_coprime h) hd hle

def cutoff (a b : ℕ → ℕ) (m : ℕ) : ℕ :=
  (node a b m 0 + size (tail a b m)) * lengthBound (node a b m 0) (b 0) (tail a b m)

theorem late (h : Compound a b m) (hm : 0 < m) {x : ℕ} (hx : cutoff a b m ≤ x)
    (hd : Gap (node a b m 0) (tail a b m) x d) : 0 < d ∧ d ≤ b 0 := by
  let i : Fin m := ⟨0, hm⟩
  have hw (j : Fin m) : node a b m 0 < tail a b m j :=
    node_lt h (Nat.zero_lt_succ _) j.isLt
  have hc : 0 < b 0 := by have := h.1 0 hm; omega
  let v : Fin m → ℕ := fun j => if j = i then a 0 else 0
  have hv : mass (tail a b m) v = node a b m 0 * b 0 := by
    rw [step_eq h hm]
    simp [mass, v, mul_ite, i, tail]
  exact eventual (node_pos h (Nat.zero_le _)) hw hc v hv hx hd

/-- The gap parameter is independent of the number of replacements. -/
theorem recurring (h : Compound a b m) (hm : 0 < m) (d : ℕ) :
    (Recurs (node a b m 0) (tail a b m) d ↔ 0 < d ∧ d ≤ b 0) ∧
    (b 0 < d → {x : ℕ | Gap (node a b m 0) (tail a b m) x d}.Finite) := by
  refine ⟨⟨?_, fun hd => initial h hm hd.1 hd.2⟩, ?_⟩
  · intro hr
    obtain ⟨x, hx, hg⟩ := hr (cutoff a b m)
    exact late h hm hx hg
  · intro hd
    apply (Finset.range (cutoff a b m)).finite_toSet.subset
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_of_not_ge fun he =>
      (Nat.not_le_of_lt hd) (late h hm he hx).2)

end InfinityGap
