import RankPositions

namespace PackingCutoff

/-- Initial segments of t+2 windows agree on each intersection.
The next positions at the two ends belong only to the end windows. -/
structure RowCuts (m r : ℕ) (π : Perm (m+r)) (t : ℕ) (u : ℕ → ℕ) : Prop where
  bound : ∀ i < t+2, u i ≤ m+r
  adjacent : ∀ i ≤ t, ∀ a < m, rank π (r+a) ≤ u i ↔ rank π a ≤ u (i+1)
  first : ∃ x < r, rank π x = u 0 + 1
  last : ∃ y, m ≤ y ∧ y < m+r ∧ rank π y = u (t+1) + 1

namespace Represents

variable {m r t : ℕ} {F : Frame m r} {π : Perm (m+r)} (hπ : Represents F π)

include hπ

theorem walk_of_cuts {u : ℕ → ℕ} (hu : RowCuts m r π t u) : F.Walk t := by
  have hg (i : ℕ) : ∃ a, i ≤ t →
      a ≤ m ∧ InGap F.q a (u i) ∧ InGap F.p a (u (i+1)) := by
    by_cases hi : i ≤ t
    · obtain ⟨a, ha, hx⟩ := F.suffix_gap (hu.bound i (by omega))
      obtain ⟨b, hb, hy⟩ := F.prefix_gap (hu.bound (i+1) (by omega))
      have : a = b := (hπ.match_iff ha hb hx hy).mp (hu.adjacent i hi)
      subst b
      exact ⟨a, fun _ => ⟨ha, hx, hy⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  let g := fun i => (hg i).choose
  have h (i : ℕ) (hi : i ≤ t) : g i ≤ m ∧ InGap F.q (g i) (u i) ∧
      InGap F.p (g i) (u (i+1)) := (hg i).choose_spec hi
  refine ⟨g, u, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, he⟩ := hu.first
    exact hπ.first_missing (h 0 (Nat.zero_le t)).1 (h 0 (Nat.zero_le t)).2.1 hx he
  · obtain ⟨y, hy, hy', he⟩ := hu.last
    exact hπ.last_missing (h t le_rfl).1 (h t le_rfl).2.2 hy hy' he
  · intro i hi
    exact ⟨(h i hi.le).1, (h (i+1) hi).1, (h i hi.le).2.2, (h (i+1) hi).2.1⟩

private theorem left_end {a : ℕ} (ha : F.Starts a) :
    ∃ x < r, rank π x = F.q a + 1 := by
  obtain ⟨ha, hgap⟩ := ha
  have h := F.q_bounds (by omega : a+1 ≤ m+1)
  have hs : F.q a + 1 ∈ Set.Icc 1 (m+r) := ⟨by omega, by omega⟩
  let x := F.pos (F.q a + 1)
  have hx : x < m+r := F.bij.1 hs
  have he : rank π x = F.q a + 1 := hπ.at_pos hs
  refine ⟨x, ?_, he⟩
  by_contra hn
  obtain ⟨i, _, hm, _, hq⟩ := hπ.aligned (by omega : x-r < m)
  rw [Nat.add_sub_of_le (by omega : r ≤ x), he] at hq
  by_cases hia : i ≤ a
  · have := F.q_mono hia (by omega)
    omega
  · have := F.q_mono (by omega : a+1 ≤ i) (by omega)
    omega

private theorem right_end {a : ℕ} (ha : F.Ends a) :
    ∃ y, m ≤ y ∧ y < m+r ∧ rank π y = F.p a + 1 := by
  obtain ⟨ha, hgap⟩ := ha
  have h := F.p_bounds (by omega : a+1 ≤ m+1)
  have hs : F.p a + 1 ∈ Set.Icc 1 (m+r) := ⟨by omega, by omega⟩
  let y := F.pos (F.p a + 1)
  have hy : y < m+r := F.bij.1 hs
  have he : rank π y = F.p a + 1 := hπ.at_pos hs
  refine ⟨y, ?_, hy, he⟩
  by_contra hn
  obtain ⟨i, _, hm, hp, _⟩ := hπ.aligned (by omega : y < m)
  by_cases hia : i ≤ a
  · have := F.p_mono hia (by omega)
    omega
  · have := F.p_mono (by omega : a+1 ≤ i) (by omega)
    omega

theorem cuts_of_walk (hw : F.Walk t) : ∃ u, RowCuts m r π t u := by
  obtain ⟨g, z, hs, he, edges⟩ := hw
  let u := fun i => if i = 0 then F.q (g 0) else
    if i ≤ t then z i else F.p (g t)
  have hq : u 0 = F.q (g 0) := by simp [u]
  have hp : u (t+1) = F.p (g t) := by simp [u]
  have hm (i : ℕ) (hi : i ≤ t) : g i ≤ m := by
    by_cases h : i = t
    · subst i
      exact he.1
    · exact (edges i (by omega)).1
  have hz (i : ℕ) (hi : i < t) : u (i+1) = z (i+1) := by
    simp [u, show i+1 ≤ t from hi]
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hs' := hs.1
    have he' := he.1
    cases i with
    | zero =>
      rw [hq]
      exact (F.q_bounds (by omega : g 0 ≤ m+1)).2.trans (Nat.add_le_add_right hs.1 r)
    | succ i =>
      by_cases h : i < t
      · rw [hz i h]
        exact F.edge_bound (edges i h)
      · have heq : i = t := by omega
        subst i
        rw [hp]
        exact (F.p_bounds (by omega : g t ≤ m+1)).2.trans (Nat.add_le_add_right he.1 r)
  · intro i hi
    have hx : InGap F.q (g i) (u i) := by
      cases i with
      | zero =>
        rw [hq]
        exact ⟨le_rfl, F.qinc _ hs.1⟩
      | succ j =>
        rw [hz j hi]
        exact (edges j hi).2.2.2
    have hy : InGap F.p (g i) (u (i+1)) := by
      by_cases h : i = t
      · subst i
        rw [hp]
        exact ⟨le_rfl, F.pinc _ he.1⟩
      · rw [hz i (by omega)]
        exact (edges i (by omega)).2.2.1
    exact (hπ.match_iff (hm i hi) (hm i hi) hx hy).mpr rfl
  · rw [hq]
    exact hπ.left_end hs
  · rw [hp]
    exact hπ.right_end he

end Represents
end PackingCutoff

#print axioms PackingCutoff.Represents.walk_of_cuts
#print axioms PackingCutoff.Represents.cuts_of_walk
