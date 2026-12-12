import IntervalAnswer

/-! Include the one-generator sequence, whose gap set is empty. -/
namespace InfinityGap

theorem singleton_empty (a b : ℕ → ℕ) (x d : ℕ) :
    ¬ Gap (node a b 0 0) (tail a b 0) x d := by
  have unique (r) (hr : HasLength (node a b 0 0) (tail a b 0) x r) : r = x := by
    obtain ⟨z, hz, _, j, hj, he⟩ := (lengths_iff (node a b 0) 0 x r).mpr hr
    have he' : z 0 = r := (Nat.eq_zero_of_le_zero hj) ▸ he
    rw [prefix_zero, he'] at hz
    simpa [node] using hz
  rintro ⟨p, hpq, hp, hq, _⟩
  have := unique _ hp
  have := unique _ hq
  omega

/-- For every finite compound sequence the union of the infinity gaps is
exactly {1,…,D}, with D = 0 for a single generator. -/
theorem global_interval {a b : ℕ → ℕ} {m : ℕ} (h : Compound a b m) :
    ∃ D, (∀ d, (∃ x, Gap (node a b m 0) (tail a b m) x d) ↔ 0 < d ∧ d ≤ D) ∧
      (m = 0 → D = 0) ∧ (0 < m → b 0 ≤ D) ∧
      (b 0 < D → ∃ x < cutoff a b m, Gap (node a b m 0) (tail a b m) x D) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    refine ⟨0, ?_, fun _ => rfl, by omega, ?_⟩
    · intro d
      exact iff_of_false (fun ⟨x, hx⟩ => singleton_empty a b x d hx) (by omega)
    · intro hd
      omega
  · obtain ⟨D, hb, hu, hc⟩ := interval h hm
    exact ⟨D, hu, by omega, fun _ => hb, hc⟩

end InfinityGap
