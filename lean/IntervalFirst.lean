import IntervalExtend

/-! The first prefix containing witnesses on both sides of a gap. -/
namespace InfinityGap

def Crosses (w : ℕ → ℕ) (x p q k : ℕ) : Prop :=
  (∃ z, prefixMass w z k = x ∧ BoundedBy z k p) ∧
  (∃ z, prefixMass w z k = x ∧ ∃ i ≤ k, q ≤ z i)

theorem first_cross {w : ℕ → ℕ} {m x p q : ℕ} (hw : 0 < w 0) (hpq : p < q)
    (hp : FiberLength w m x p) (hq : FiberLength w m x q) :
    ∃ i < m, Crosses w x p q (i+1) ∧ ¬ Crosses w x p q i := by
  classical
  have hm : Crosses w x p q m := by
    obtain ⟨u, hu, hb, _⟩ := hp
    obtain ⟨v, hv, _, j, hj, he⟩ := hq
    exact ⟨⟨u, hu, hb⟩, ⟨v, hv, j, hj, he.ge⟩⟩
  have hzero : ¬ Crosses w x p q 0 := by
    rintro ⟨⟨u, hu, hb⟩, v, hv, j, hj, he⟩
    have hj0 : j = 0 := by omega
    subst j
    rw [prefix_zero] at hu hv
    have hle : v 0 ≤ u 0 := Nat.le_of_mul_le_mul_left (hv.trans hu.symm).le hw
    exact (not_le.mpr hpq) (he.trans (hle.trans (hb 0 le_rfl)))
  have h : ∃ k, Crosses w x p q k := ⟨m, hm⟩
  have hfirst := Nat.find_spec h
  have hne : Nat.find h ≠ 0 := fun e => hzero (e ▸ hfirst)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hbound := Nat.find_min' h hm
  rw [hi] at hfirst
  exact ⟨i, by omega, hfirst, Nat.find_min h (by omega)⟩

theorem dichotomy {w z : ℕ → ℕ} {m k x p q : ℕ} (hk : k ≤ m)
    (hz : prefixMass w z k = x)
    (hg : ∀ r, p < r → r < q → ¬ FiberLength w m x r) :
    BoundedBy z k p ∨ ∃ j ≤ k, q ≤ z j := by
  obtain ⟨r, hr⟩ := peak_exists z k
  rcases le_or_gt r p with h | h
  · exact Or.inl fun j hj => (hr.1 j hj).trans h
  · have hqr : q ≤ r := le_of_not_gt fun hl =>
      hg r h hl (extend_length hk ⟨z, hz, hr⟩)
    obtain ⟨j, hj, he⟩ := hr.2
    exact Or.inr ⟨j, hj, hqr.trans he.ge⟩

end InfinityGap
