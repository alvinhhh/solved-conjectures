import IntervalDescend
import IntervalFirst
import IntervalReduce

namespace InfinityGap

theorem isolate {w b z u : ℕ → ℕ} {i m A x p q : ℕ}
    (hc : Cuts w b m) (hi : i < m) (hw : 0 < w (i+1))
    (he : w i * b i = w (i+1) * A) (hB : 0 < b i)
    (hg : ∀ r, p < r → r < q → ¬ FiberLength w m x r)
    (hs : Separate w m x p q) (hz : prefixMass w z (i+1) = x) (hu : prefixMass w u i = x)
    (hp : 0 < z (i+1))
    (hop : ∀ y, prefixMass w y i = x →
      (BoundedBy z (i+1) p → ∃ j ≤ i, q ≤ y j) ∧
      ((∃ j ≤ i+1, q ≤ z j) → BoundedBy y i p)) :
    ∀ v, prefixMass w v (i+1) = x → 0 < v i → 0 < v (i+1) → False := by
  intro v hv hvi hvlast
  obtain ⟨t, ht, y, hy, hyi, _⟩ := reduce_last hc hi hw he hz hu
  have htpos : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.mul_zero] at ht
    omega
  have hii := Nat.le_succ i
  obtain ⟨y', hy', left, right⟩ := extend_prefix (w := w) (z := y) hii
  have hmass := hy'.trans hy
  have hpos : 0 < y' i := by
    rw [left i le_rfl, hyi]
    exact Nat.add_pos_right _ (Nat.mul_pos hB htpos)
  -- Sharing the last coordinate forces v and z onto the same side of the gap.
  rcases dichotomy hi hz hg with zl | zh <;> rcases dichotomy hi hv hg with vl | vh
  · obtain ⟨j, hj, hq⟩ := (hop y hy).1 zl
    have high : ∃ j ≤ i+1, q ≤ y' j :=
      ⟨j, hj.trans hii, by rw [left j hj]; exact hq⟩
    exact hs (i+1) hi v y' hv hmass vl high i hii hvi hpos
  · exact hs (i+1) hi z v hz hv zl vh (i+1) le_rfl hp hvlast
  · exact hs (i+1) hi v z hv hz vl zh (i+1) le_rfl hvlast hp
  · have low : BoundedBy y' (i+1) p := by
      intro j _
      rcases le_or_gt j i with h | h
      · rw [left j h]
        exact (hop y hy).2 zh j h
      · rw [right j h]
        exact Nat.zero_le _
    exact hs (i+1) hi y' v hmass hv low vh i hii hpos hvi

end InfinityGap
