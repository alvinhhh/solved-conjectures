import RegionDefs

open Classical Finset SketchLimit
namespace SketchRegion

private theorem positive_weight {n : ℕ} {x : Cube n} (hx : x ≠ 0) : 0 < wt x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

theorem choose_fork {V : Type} [AddCommGroup V] [Module Bit V] {n k : ℕ}
    {A : Cube (n+1) →ₗ[Bit] V} {u v : Cube (n+1)}
    (hu : A u = 0) (hv : A v = 0) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hd : u ≠ v)
    (hs : (Finset.univ.filter fun i => u i ≠ 0 ∨ v i ≠ 0).card ≤ k+2) :
    ∃ (i : Fin (n+1)) (x w : Cube (n+1)), A x = 0 ∧ A w = 0 ∧ x i = 1 ∧ w i = 0 ∧
      (2 * wt x ≤ k+2 ∨ (3 * off x w ≤ k+2 ∧ off x w + wt w ≤ k+2)) := by
  have hz : A (u + v) = 0 := by rw [map_add, hu, hv, add_zero]
  have hz0 : u + v ≠ 0 := by
    intro h
    apply hd
    ext i
    exact (show ∀ a b : Bit, a + b = 0 → a = b by decide) _ _ (congrFun h i)
  have hpu := positive_weight hu0
  have hpv := positive_weight hv0
  have hpz := positive_weight hz0
  let s := (univ.filter fun i => u i ≠ 0 ∨ v i ≠ 0).card
  -- The three possible nonzero coordinate pairs partition the union.
  have counts :
      off u v + wt v = s ∧ off v u + wt u = s ∧
      off u (u + v) + wt (u + v) = s ∧ off u v + off v u = wt (u + v) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [off, wt, s, card_filter, Pi.add_apply, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      generalize u i = a
      generalize v i = b
      revert a b
      decide
  change s ≤ k+2 at hs
  suffices ∃ x w : Cube (n+1), A x = 0 ∧ A w = 0 ∧ 0 < off x w ∧
      (2 * wt x ≤ k+2 ∨ (3 * off x w ≤ k+2 ∧ off x w + wt w ≤ k+2)) by
    obtain ⟨x, w, hx, hw, hp, hb⟩ := this
    obtain ⟨i, hi⟩ := card_pos.mp hp
    obtain ⟨_, hxi, hwi⟩ := mem_filter.mp hi
    exact ⟨i, x, w, hx, hw, (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ hxi, hwi, hb⟩
  by_cases h : 2 * wt u ≤ k+2
  · exact ⟨u, 0, hu, map_zero A, by simpa [off, wt] using hpu, .inl h⟩
  by_cases h' : 2 * wt v ≤ k+2
  · exact ⟨v, 0, hv, map_zero A, by simpa [off, wt] using hpv, .inl h'⟩
  by_cases h'' : 2 * wt (u + v) ≤ k+2
  · exact ⟨u + v, 0, hz, map_zero A, by simpa [off, wt] using hpz, .inl h''⟩
  -- Otherwise every class is occupied and one has size at most a third.
  have choice : 3 * off u v ≤ k+2 ∨ 3 * off v u ≤ k+2 ∨ 3 * off u (u + v) ≤ k+2 := by
    omega
  rcases choice with h₁ | h₂ | h₃
  · exact ⟨u, v, hu, hv, by omega, .inr ⟨h₁, by omega⟩⟩
  · exact ⟨v, u, hv, hu, by omega, .inr ⟨h₂, by omega⟩⟩
  · exact ⟨u, u + v, hu, hz, by omega, .inr ⟨h₃, by omega⟩⟩

end SketchRegion
