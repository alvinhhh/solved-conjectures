import IntervalOrient
import IntervalIsolate
import IntervalTrade

/-! A first crossing without shared coordinates is a single pure exchange. -/
namespace InfinityGap

theorem crossing {w a b : ℕ → ℕ} {m x p q : ℕ}
    (hc : Cuts w b m) (hw : ∀ j ≤ m, 0 < w j)
    (he : ∀ j < m, w j * b j = w (j+1) * a j)
    (hab : ∀ j < m, 1 < a j ∧ a j < b j)
    (hpq : p < q) (hp : FiberLength w m x p) (hq : FiberLength w m x q)
    (hg : ∀ r, p < r → r < q → ¬ FiberLength w m x r)
    (hs : Separate w m x p q) :
    ∃ i < m, x = w i * b i ∧ a i ≤ p ∧ q ≤ b i ∧
      ∀ y, prefixMass w y i = w i * b i → ∃ j ≤ i, q ≤ y j := by
  obtain ⟨i, hi, hy, hn⟩ := first_cross (hw 0 (Nat.zero_le _)) hpq hp hq
  obtain ⟨z, u, hz, hu, hpos, hdis, hop⟩ := orient hi hpq hg hs hy hn
  obtain ⟨ha, hb⟩ := hab i hi
  have hb' : 0 < b i := by omega
  have hm := isolate hc hi (hw _ hi) (he i hi) hb' hg hs hz hu hpos hop
  obtain ⟨hx, heq, hzero⟩ :=
    pure_trade hc hi (hw _ hi) (he i hi) (by omega) hb' hz hu hpos hdis hm
  obtain ⟨v, hv, hvp⟩ := pure_prefix (w := w) i (b i)
  have low : BoundedBy z (i+1) p := by
    rcases dichotomy hi hz hg with hl | hh
    · exact hl
    have hvl := (hop v (hv.trans hx.symm)).2 hh
    obtain ⟨j, hj, hjq⟩ := hh
    obtain ⟨k, hk, hkv⟩ := hvp.2
    have := hvl k hk
    rcases Nat.lt_or_eq_of_le hj with hj' | hj'
    · have := hzero j (Nat.le_of_lt_succ hj')
      omega
    · have haq : q ≤ a i := hjq.trans_eq (by rw [hj']; exact heq)
      omega
  have high (y) (hy : prefixMass w y i = w i * b i) := (hop y (hy.trans hx.symm)).1 low
  obtain ⟨j, hj, hjq⟩ := high v hv
  exact ⟨i, hi, hx, heq ▸ low (i+1) le_rfl, hjq.trans (hvp.1 j hj), high⟩

end InfinityGap
