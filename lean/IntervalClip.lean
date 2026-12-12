import IntervalBasic

namespace InfinityGap
open Finset

private theorem append_bound (w u : ℕ → ℕ) {k p c : ℕ} (hu : BoundedBy u k p)
    (hc : c ≤ p) : ∃ y, prefixMass w y (k+1) = prefixMass w u k + w (k+1) * c ∧
      BoundedBy y (k+1) p := by
  let y := fun j => if j ≤ k then u j else c
  have he : prefixMass w y k = prefixMass w u k := by
    apply sum_congr rfl
    intro j hj
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    simp [y, h]
  refine ⟨y, ?_, ?_⟩
  · rw [prefix_succ, he]
    simp [y]
  · intro j _
    by_cases h : j ≤ k
    · simpa [y, h] using hu j h
    · simpa [y, h] using hc

private theorem first_mass (w : ℕ → ℕ) (k : ℕ) {s p : ℕ} (hs : s ≤ p) :
    ∃ u, prefixMass w u k = w 0 * s ∧ BoundedBy u k p := by
  let u := fun j : ℕ => if j = 0 then s else 0
  refine ⟨u, ?_, ?_⟩
  · induction k with
    | zero => simp [prefix_zero, u]
    | succ k ih => rw [prefix_succ, ih]; simp [u]
  · intro j _
    cases j <;> simp [u, hs]

theorem clip {w z : ℕ → ℕ} {i t s p : ℕ} (hp : BoundedBy z i p) (hw : 0 < w 0)
    (hs : s ≤ t) (hm : w 0 * t ≤ prefixMass w z i)
    (hd : ∀ j < i, w (j+1) ∣ (w 0 * t - prefixMass w z j)) :
    ∃ y, prefixMass w y i + w 0 * t = prefixMass w z i + w 0 * s ∧
      BoundedBy y i (max s p) := by
  induction i with
  | zero =>
    rw [prefix_zero] at hm
    have ht : t ≤ z 0 := Nat.le_of_mul_le_mul_left hm hw
    have hz := hp 0 le_rfl
    refine ⟨fun _ => z 0 - t + s, ?_, ?_⟩
    · rw [prefix_zero, prefix_zero, Nat.mul_add, Nat.mul_sub]
      omega
    · intro j _
      change z 0 - t + s ≤ max s p
      omega
  | succ k ih =>
    have hz := hp (k+1) le_rfl
    rw [prefix_succ] at hm
    by_cases h : w 0 * t ≤ prefixMass w z k
    · obtain ⟨u, hu, hb⟩ := ih (fun j hj => hp j (by omega)) h (fun j hj => hd j (by omega))
      obtain ⟨y, he, hy⟩ := append_bound w u hb (hz.trans (le_max_right s p))
      exact ⟨y, by rw [he, prefix_succ]; omega, hy⟩
    · -- The last coordinate must cover the entire shortfall.
      obtain ⟨q, hq⟩ := hd k (by omega)
      have hw' : 0 < w (k+1) := by
        apply Nat.pos_of_ne_zero
        intro he
        rw [he, Nat.zero_mul] at hm
        omega
      have hle : q ≤ z (k+1) := Nat.le_of_mul_le_mul_left (by omega) hw'
      obtain ⟨u, hu, hb⟩ := first_mass w k (le_max_left s p)
      have hc : z (k+1) - q ≤ max s p := by omega
      obtain ⟨y, he, hy⟩ := append_bound w u hb hc
      refine ⟨y, ?_, hy⟩
      have hsplit : w (k+1) * (z (k+1) - q) + w (k+1) * q = w (k+1) * z (k+1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      rw [he, hu, prefix_succ]
      omega

end InfinityGap
