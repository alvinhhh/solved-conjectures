import CubePropagate

namespace CubeLayer

open Finset

variable {n : ℕ} {C : Type} {R : LayerMarks n C}

private theorem unchanged_of_other {i j k : Fin n} {b : Bool} {z : Vertex n}
    (h : OneChange R i b) (hz : z i = b) (hki : k ≠ i)
    (hk : i ∈ marked R (flip z k) ↔ i ∉ marked R z) (hji : j ≠ i) (hjk : j ≠ k) :
    i ∈ marked R (flip z j) ↔ i ∈ marked R z := by
  have hn : ¬ (i ∈ marked R (flip z j) ↔ i ∉ marked R z) :=
    fun hj => hjk ((h z hz).unique ⟨hji, hj⟩ ⟨hki, hk⟩)
  constructor
  · intro hm
    by_contra hu
    exact hn (iff_of_true hm hu)
  · intro hm
    by_contra hu
    exact hn (iff_of_false hu (not_not.mpr hm))

/-- If each vertex has exactly one free flip changing its mark, the marked
vertices of the layer form a face cut out by a single free bit. -/
theorem coordinate_on_layer {i : Fin n} {b : Bool} (h : OneChange R i b) :
    ∃ k : Fin n, k ≠ i ∧ ∃ v : Bool, ∀ x : Vertex n, x i = b →
      (i ∈ marked R x ↔ x k = v) := by
  let a : Vertex n := fun _ => b
  obtain ⟨k, ⟨hki, ha⟩, _⟩ := h a rfl
  obtain ⟨v, hv⟩ : ∃ v : Bool, i ∈ marked R a ↔ a k = v := by
    by_cases hm : i ∈ marked R a
    · exact ⟨a k, iff_of_true hm rfl⟩
    · exact ⟨!(a k), iff_of_false hm ((show ∀ u : Bool, u ≠ !u by decide) (a k))⟩
  refine ⟨k, hki, v, ?_⟩
  intro x hx
  let P := fun z : Vertex n => (i ∈ marked R z ↔ z k = v) ∧
    (i ∈ marked R (flip z k) ↔ i ∉ marked R z)
  suffices hpx : P x from hpx.1
  refine propagate (x := a) (y := x) {i} (by simpa [a] using hx) P ⟨hv, ha⟩ ?_
  intro z hz hp j hj
  obtain ⟨hm, hk⟩ := hp
  have hback : i ∈ marked R (flip (flip z k) k) ↔ i ∉ marked R (flip z k) := by
    rw [flip_twice, hk, not_not]
  by_cases hjk : j = k
  · subst j
    refine ⟨?_, hback⟩
    rw [hk, hm, flip_self]
    exact (show ∀ u w : Bool, u ≠ w ↔ (!u) = w by decide) _ _
  -- Both endpoints of the changing edge keep their marks under the j-flip.
  have hzi : z i = b := hz i (mem_singleton_self i)
  have hji : j ≠ i := by simpa using hj
  have h₀ := unchanged_of_other h hzi hki hk hji hjk
  have h₁ := unchanged_of_other h ((flip_other z hki.symm).trans hzi) hki hback hji hjk
  have comm : flip (flip z j) k = flip (flip z k) j := by
    funext l
    by_cases hl : l = j
    · subst l
      simp [flip, hjk]
    · simp [flip, hl]
  refine ⟨?_, ?_⟩
  · rw [h₀, hm, flip_other z (Ne.symm hjk)]
  · rw [comm, h₁, h₀, hk]

end CubeLayer
