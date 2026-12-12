import NormAnswer
import IntervalBridge
import Mathlib.Data.Finset.Max

namespace InfinityGap
open Finset

private theorem gap_le_mass {a b : ℕ → ℕ} {m x d : ℕ} (h : Compound a b m)
    (hg : Gap (node a b m 0) (tail a b m) x d) : d ≤ x := by
  obtain ⟨p, _, _, hq, _⟩ := hg
  obtain ⟨z, hz, _, i, hi, he⟩ := (lengths_iff (node a b m) m x (p+d)).mpr hq
  have hterm : node a b m i * z i ≤ x := (prefix_term hi).trans_eq hz
  have hle := Nat.mul_le_mul_right (z i) (show 1 ≤ node a b m i from node_pos h hi)
  rw [Nat.one_mul] at hle
  omega

theorem maximum {a b : ℕ → ℕ} {m : ℕ} (h : Compound a b m) (hm : 0 < m) :
    ∃ D, b 0 ≤ D ∧ (∃ x, Gap (node a b m 0) (tail a b m) x D) ∧
      (∀ x d, Gap (node a b m 0) (tail a b m) x d → d ≤ D) ∧
      (b 0 < D → ∃ x < cutoff a b m, Gap (node a b m 0) (tail a b m) x D) := by
  classical
  let S := (range (cutoff a b m + b 0 + 1)).filter fun d =>
    ∃ x, Gap (node a b m 0) (tail a b m) x d
  have member {x d : ℕ} (hg : Gap (node a b m 0) (tail a b m) x d) : d ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, x, hg⟩
    rcases lt_or_ge x (cutoff a b m) with hx | hx
    · have := gap_le_mass h hg
      omega
    · have := (late h hm hx hg).2
      omega
  have hb : 0 < b 0 := by have := h.1 0 hm; omega
  obtain ⟨_, _, hg⟩ := initial h hm hb le_rfl 0
  obtain ⟨D, hD, hmax⟩ := S.exists_max_image id ⟨b 0, member hg⟩
  obtain ⟨x, hx⟩ := (mem_filter.mp hD).2
  refine ⟨D, hmax _ (member hg), ⟨x, hx⟩, fun _ _ hd => hmax _ (member hd), ?_⟩
  intro hbig
  exact ⟨x, lt_of_not_ge fun hlate => hbig.not_ge (late h hm hlate hx).2, hx⟩

end InfinityGap
