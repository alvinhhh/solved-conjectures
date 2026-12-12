import IntervalExtend

namespace InfinityGap

def Separate (w : ℕ → ℕ) (m x p q : ℕ) : Prop :=
  ∀ k ≤ m, ∀ u v, prefixMass w u k = x → prefixMass w v k = x →
    BoundedBy u k p → (∃ i ≤ k, q ≤ v i) → ∀ j ≤ k, 0 < u j → 0 < v j → False

theorem descend {w : ℕ → ℕ} {m x p q : ℕ} (hw : ∀ j ≤ m, 0 < w j)
    (hp : p+1 < q) (hgap : ∀ r, p < r → r < q → ¬ FiberLength w m x r)
    (hn : ¬ Separate w m x p q) :
    ∃ y u v, y < x ∧ u ≤ p ∧ q ≤ v+1 ∧ FiberLength w m y u ∧ FiberLength w m y v ∧
      ∀ r, u < r → r < v → ¬ FiberLength w m y r := by
  by_contra hnone
  apply hn
  rintro k hk u v hu hv hlo ⟨i, hi, hqi⟩ j hj huj hvj
  obtain ⟨u', hu', ul, ur⟩ := extend_prefix (w := w) (z := u) hk
  obtain ⟨v', hv', vl, _⟩ := extend_prefix (w := w) (z := v) hk
  have low : BoundedBy u' m p := by
    intro a _
    rcases le_or_gt a k with h | h
    · rw [ul a h]; exact hlo a h
    · rw [ur a h]; exact Nat.zero_le _
  have high : ∃ a ≤ m, q ≤ v' a := ⟨i, hi.trans hk, by rw [vl i hi]; exact hqi⟩
  have hwj := hw j (hj.trans hk)
  have hx : 0 < x :=
    (Nat.mul_pos hwj huj).trans_le ((prefix_term hj).trans_eq hu)
  obtain ⟨hl, ⟨r, hr, hr'⟩, hg⟩ :=
    shorten hwj (hj.trans hk) (hu'.trans hu) (hv'.trans hv) low high
      (by rw [ul j hj]; exact huj) (by rw [vl j hj]; exact hvj) hgap
  obtain ⟨a, b, ha, hb, hfa, hfb, hab⟩ :=
    gap_inside (show p < q-1 by omega) hl ⟨r, by omega, hr'⟩
      (fun c hc hc' => hg c hc (by omega))
  exact hnone ⟨x-w j, a, b, Nat.sub_lt hx hwj, ha, by omega, hfa, hfb, hab⟩

end InfinityGap
