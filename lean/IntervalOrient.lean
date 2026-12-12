import IntervalFirst
import IntervalDescend

/-! At the first crossing, the new coordinate distinguishes the two sides. -/
namespace InfinityGap

theorem orient {w : ℕ → ℕ} {i m x p q : ℕ} (hi : i < m) (hpq : p < q)
    (hg : ∀ r, p < r → r < q → ¬ FiberLength w m x r)
    (hs : Separate w m x p q) (hy : Crosses w x p q (i+1))
    (hn : ¬ Crosses w x p q i) :
    ∃ z u, prefixMass w z (i+1) = x ∧ prefixMass w u i = x ∧ 0 < z (i+1) ∧
      (∀ y, prefixMass w y i = x → ∀ j ≤ i, 0 < z j → 0 < y j → False) ∧
      (∀ y, prefixMass w y i = x →
        (BoundedBy z (i+1) p → ∃ j ≤ i, q ≤ y j) ∧
        ((∃ j ≤ i+1, q ≤ z j) → BoundedBy y i p)) := by
  obtain ⟨⟨l, hl, low⟩, h, hh, high⟩ := hy
  have restrict_high (he : h (i+1) = 0) : ∃ j ≤ i, q ≤ h j := by
    obtain ⟨j, hj, hq⟩ := high
    have hne : j ≠ i+1 := by
      intro heq
      rw [heq, he] at hq
      omega
    exact ⟨j, by omega, hq⟩
  have restrict_low : BoundedBy l i p := fun j hj => low j (Nat.le_succ_of_le hj)
  by_cases hpos : 0 < l (i+1)
  · have he : h (i+1) = 0 := Nat.eq_zero_of_not_pos
      (hs _ hi l h hl hh low high _ le_rfl hpos)
    have hm : prefixMass w h i = x := by simpa [prefix_succ, he] using hh
    have side (y : ℕ → ℕ) (hy : prefixMass w y i = x) : ∃ j ≤ i, q ≤ y j := by
      rcases dichotomy hi.le hy hg with hlow | hhigh
      · exact (hn ⟨⟨y, hy, hlow⟩, h, hm, restrict_high he⟩).elim
      · exact hhigh
    refine ⟨l, h, hl, hm, hpos, ?_, ?_⟩
    · intro y hy j hj hlj hyj
      obtain ⟨v, hv, left, _⟩ := extend_prefix (w := w) (z := y) (Nat.le_succ i)
      obtain ⟨k, hk, hq⟩ := side y hy
      apply hs _ hi l v hl (hv.trans hy) low _ j (Nat.le_succ_of_le hj) hlj
      · rw [left j hj]; exact hyj
      · exact ⟨k, Nat.le_succ_of_le hk, by rw [left k hk]; exact hq⟩
    · intro y hy
      refine ⟨fun _ => side y hy, ?_⟩
      rintro ⟨j, hj, hq⟩
      exact ((not_le.mpr hpq) (hq.trans (low j hj))).elim
  · have he := Nat.eq_zero_of_not_pos hpos
    have hm : prefixMass w l i = x := by simpa [prefix_succ, he] using hl
    have side (y : ℕ → ℕ) (hy : prefixMass w y i = x) : BoundedBy y i p := by
      rcases dichotomy hi.le hy hg with hlow | hhigh
      · exact hlow
      · exact (hn ⟨⟨l, hm, restrict_low⟩, y, hy, hhigh⟩).elim
    have hpos' : 0 < h (i+1) := by
      by_contra hneg
      have hzero := Nat.eq_zero_of_not_pos hneg
      obtain ⟨j, hj, hq⟩ := restrict_high hzero
      have hmi : prefixMass w h i = x := by simpa [prefix_succ, hzero] using hh
      exact (not_le.mpr hpq) (hq.trans (side h hmi j hj))
    refine ⟨h, l, hh, hm, hpos', ?_, ?_⟩
    · intro y hy j hj hhj hyj
      obtain ⟨v, hv, left, right⟩ := extend_prefix (w := w) (z := y) (Nat.le_succ i)
      have low' : BoundedBy v (i+1) p := by
        intro k _
        rcases le_or_gt k i with hk | hk
        · rw [left k hk]; exact side y hy k hk
        · rw [right k hk]; exact Nat.zero_le _
      exact hs _ hi v h (hv.trans hy) hh low' high j (Nat.le_succ_of_le hj)
        (by rw [left j hj]; exact hyj) hhj
    · intro y hy
      refine ⟨?_, fun _ => side y hy⟩
      intro hlow
      obtain ⟨j, hj, hq⟩ := high
      exact ((not_le.mpr hpq) (hq.trans (hlow j hj))).elim

end InfinityGap
