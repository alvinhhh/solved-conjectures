import IntervalBasic

/-! Moving the last coefficient to the preceding coordinate. -/
namespace InfinityGap
open Finset

private def put (z : ℕ → ℕ) (i c j : ℕ) := if j = i then c else z j

private theorem before_put (w z : ℕ → ℕ) (i c : ℕ) :
    (∑ j ∈ range i, w j * put z i c j) = ∑ j ∈ range i, w j * z j := by
  refine sum_congr rfl fun j hj => ?_
  simp [put, (mem_range.mp hj).ne]

private theorem mass_put (w z : ℕ → ℕ) (i c : ℕ) :
    prefixMass w (put z i c) i = (∑ j ∈ range i, w j * z j) + w i * c := by
  rw [prefixMass, sum_range_succ, before_put]
  simp [put]

theorem reduce_last {w b z u : ℕ → ℕ} {i m A x : ℕ}
    (hc : Cuts w b m) (hi : i < m) (hw : 0 < w (i+1))
    (he : w i * b i = w (i+1) * A)
    (hz : prefixMass w z (i+1) = x) (hu : prefixMass w u i = x) :
    ∃ t, z (i+1) = A*t ∧ ∃ y, prefixMass w y i = x ∧ y i = z i + b i*t ∧
      (∀ j ≤ i, z j ≤ y j) := by
  have hprev : prefixMass w (put u (i+1) 0) i = x :=
    (before_put w u (i+1) 0).trans hu
  have hfull : prefixMass w (put u (i+1) 0) (i+1) = x := by
    rw [mass_put, Nat.mul_zero, Nat.add_zero]
    exact hu
  have hd := (hc (i+1) hi i (Nat.lt_succ_self i) z (put u (i+1) 0)
    (hz.trans hfull.symm)).dvd'
  rw [he, hprev, ← hz, prefix_succ, Nat.add_sub_cancel_left] at hd
  obtain ⟨t, ht⟩ := hd
  rw [Nat.mul_assoc] at ht
  have hzt := Nat.eq_of_mul_eq_mul_left hw ht
  refine ⟨t, hzt, put z i (z i + b i*t), ?_, by simp [put], ?_⟩
  · rw [mass_put, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc (w i) (b i), he,
      Nat.mul_assoc, ← hzt, ← hz, prefix_succ, prefixMass, sum_range_succ]
  · intro j _
    by_cases hj : j = i
    · subst j
      simp [put]
    · simp [put, hj]

theorem split_pair {w : ℕ → ℕ} {i A B t : ℕ} (he : w i * B = w (i+1) * A) :
    ∃ z, prefixMass w z (i+1) = w (i+1) * (A*(t+1)) ∧ z i = B ∧ z (i+1) = A*t := by
  let u := put (fun _ => 0) i B
  have hu : prefixMass w u i = w i * B := by
    rw [show u = put (fun _ => 0) i B by rfl, mass_put]
    simp
  refine ⟨put u (i+1) (A*t), ?_, by simp [put, u], by simp [put]⟩
  have hprev : prefixMass w (put u (i+1) (A*t)) i = w i * B :=
    (before_put w u (i+1) (A*t)).trans hu
  rw [prefix_succ, hprev, he, show put u (i+1) (A*t) (i+1) = A*t by simp [put]]
  ring

end InfinityGap
