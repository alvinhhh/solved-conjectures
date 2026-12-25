import TwinBase

namespace TwinTrade

private theorem flip_twice {P : Type} (u : P × Bool) : flip (flip u) = u := by
  simp [flip]

private theorem flip_ne {P : Type} (u : P × Bool) : flip u ≠ u := by
  intro h
  have h' := congrArg Prod.snd h
  simp [flip] at h'

private theorem sw_twice {I P : Type} (p : Pattern I P) (i : I) : p.sw (p.sw i) = i := by
  by_cases h : p.sw i = i
  · rw [h, h]
  · obtain ⟨u, rfl⟩ := p.other i h
    rw [p.swap, p.swap, flip_twice]

private theorem sw_inj {I P : Type} (p : Pattern I P) (i j : I) (h : p.sw i = p.sw j) :
    i = j := by
  rw [← sw_twice p i, h, sw_twice]

private theorem sw_idx_ne {I P : Type} (p : Pattern I P) (u : P × Bool) :
    p.sw (p.idx u) ≠ p.idx u := by
  rw [p.swap]
  exact fun h => flip_ne u (p.idx_inj h)

private theorem nxt_sw_ne {I P : Type} (p : Pattern I P) (i : I) : p.nxt (p.sw i) ≠ i := by
  by_cases h : p.sw i = i
  · rw [h]
    exact p.step i
  · obtain ⟨u, rfl⟩ := p.other i h
    have a := p.apart (flip u)
    rwa [flip_twice, ← p.swap] at a

private theorem row_match {I P : Type} (p : Pattern I P) (r : Row I P) (s : Label I) :
    (∃ x, row x = r ∧ white p x = s) ↔ ∃ x, row x = r ∧ black p x = s := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    rcases x with i | i | i | i | i | u
    · exact ⟨.inr (.inl (p.sw (p.nxt.symm i))), rfl, by simp [white, black, sw_twice]⟩
    · exact ⟨.inl i, rfl, rfl⟩
    · exact ⟨.inr (.inr (.inr (.inl i))), rfl, rfl⟩
    · exact ⟨.inr (.inr (.inl i)), rfl, rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (p.nxt i))))), rfl, rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (flip u))))), rfl, by
        simp [white, black, p.swap]⟩
  · rintro ⟨x, rfl, rfl⟩
    rcases x with i | i | i | i | i | u
    · exact ⟨.inr (.inl i), rfl, rfl⟩
    · exact ⟨.inl (p.nxt (p.sw i)), rfl, rfl⟩
    · exact ⟨.inr (.inr (.inr (.inl i))), rfl, rfl⟩
    · exact ⟨.inr (.inr (.inl i)), rfl, rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (p.nxt.symm i))))), rfl, by simp [white, black]⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (flip u))))), rfl, by
        simp [white, black, p.swap, flip_twice]⟩

private theorem col_match {I P : Type} (p : Pattern I P) (c s : Label I) :
    (∃ x, col p x = c ∧ white p x = s) ↔ ∃ x, col p x = c ∧ black p x = s := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    rcases x with i | i | i | i | i | u
    · exact ⟨.inr (.inr (.inr (.inl i))), rfl, rfl⟩
    · exact ⟨.inr (.inr (.inl i)), rfl, rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl i)))), rfl, rfl⟩
    · exact ⟨.inl i, rfl, rfl⟩
    · by_cases h : p.sw i = i
      · exact ⟨.inr (.inl i), rfl, by simp [white, black, h]⟩
      · obtain ⟨u, rfl⟩ := p.other i h
        exact ⟨.inr (.inr (.inr (.inr (.inr u)))), rfl, rfl⟩
    · exact ⟨.inr (.inl (p.idx u)), rfl, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    rcases x with i | i | i | i | i | u
    · exact ⟨.inr (.inr (.inr (.inl i))), rfl, rfl⟩
    · by_cases h : p.sw i = i
      · exact ⟨.inr (.inr (.inr (.inr (.inl i)))), rfl, by simp [white, black, h]⟩
      · obtain ⟨u, rfl⟩ := p.other i h
        exact ⟨.inr (.inr (.inr (.inr (.inr u)))), rfl, rfl⟩
    · exact ⟨.inr (.inl i), rfl, rfl⟩
    · exact ⟨.inl i, rfl, rfl⟩
    · exact ⟨.inr (.inr (.inl i)), rfl, rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (p.idx u))))), rfl, rfl⟩

/-- Pair uniqueness, disjointness and equality of projections for every pattern. -/
theorem pairs {I P : Type} [Nonempty I] (p : Pattern I P) : Pairs p := by
  have hi : ∀ u v, p.idx u = p.idx v → u = v := fun _ _ h => p.idx_inj h
  have hs := sw_inj p
  have hn := p.step
  have hu := sw_idx_ne p
  have hw := nxt_sw_ne p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, row_match p, col_match p, ?_, ?_, ?_⟩
  · intro x y h
    rcases x with i | i | i | i | i | u <;> rcases y with j | j | j | j | j | v <;>
      simp [row, col] at h
    all_goals grind
  · intro x y h
    rcases x with i | i | i | i | i | u <;> rcases y with j | j | j | j | j | v <;>
      simp [row, white] at h
    all_goals grind
  · intro x y h
    rcases x with i | i | i | i | i | u <;> rcases y with j | j | j | j | j | v <;>
      simp [row, black] at h
    all_goals grind
  · intro x y h
    rcases x with i | i | i | i | i | u <;> rcases y with j | j | j | j | j | v <;>
      simp [col, white] at h
    all_goals grind
  · intro x y h
    rcases x with i | i | i | i | i | u <;> rcases y with j | j | j | j | j | v <;>
      simp [col, black] at h
    all_goals grind
  · intro x h
    rcases x with i | i | i | i | i | u <;> simp [white, black] at h
    all_goals grind
  · obtain ⟨i⟩ := ‹Nonempty I›
    rintro (b | j | t)
    · cases b
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inl i)))), rfl⟩
    · exact ⟨.inr (.inr (.inl j)), rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (t, true))))), rfl⟩
  · rintro ⟨b, i⟩
    cases b
    · exact ⟨.inr (.inl i), rfl⟩
    · exact ⟨.inl i, rfl⟩
  · rintro ⟨b, i⟩
    cases b
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (.inl i), rfl⟩

end TwinTrade

#print axioms TwinTrade.pairs
