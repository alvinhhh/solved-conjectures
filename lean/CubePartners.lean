import CubeLong

namespace CubeLayer

variable {n r : ℕ} {C : Type} {E : Edges n C} {R : LayerMarks n C}

/-- The shape of a layer determines the pair chosen for each color. -/
theorem shape_pairs (hr : 2 ≤ r) (hn : n = r + 3) (h : Cover r E) (hc : Chosen E R)
    (ha : ∀ i x c d, R i c x → R i d (antipode x i) → c = d)
    {T : Targets n} (sh : Shape (marked R) T)
    (hp : ∀ i b, T i b = none → ∀ x : Vertex n, x i = b →
      (i ∈ marked R (antipode x i) ↔ i ∈ marked R x)) : Pairs R T := by
  intro i b c
  obtain ⟨u, v, hu, hv, he, _, _, marks⟩ := hc i b c
  have ru : R i c u := (marks u hu).mpr (Or.inl rfl)
  have mu : i ∈ marked R u := mem_marked.mpr ⟨c, ru⟩
  have paired : v = partner u i (T i b) := by
    cases ht : T i b with
    | none =>
      -- The marked antipode has the same color, so it is the other endpoint.
      obtain ⟨d, rd⟩ := mem_marked.mp ((hp i b ht u hu).mpr mu)
      have eq := ha i u c d ru rd
      subst d
      have hi : antipode u i i = b := by simp [antipode, hu]
      rcases (marks _ hi).mp rd with e | e
      · have dist : 4 ≤ hamming u (antipode u i) := by
          rw [hamming_antipode]
          omega
        rw [e, hamming_self] at dist
        omega
      · exact e.symm
    | some k =>
      -- The target bit agrees, exhausting the one extra bit a long edge can fix.
      obtain ⟨hki, _, bit⟩ := sh.2 i b k ht
      have rv : R i c v := (marks v hv).mpr (Or.inr rfl)
      have same : v k = u k :=
        ((bit v hv).mp (mem_marked.mpr ⟨c, rv⟩)).trans ((bit u hu).mp mu).symm
      have far := (h.edges u v).mp ⟨c, he⟩
      rcases long_edge hn (hv.trans hu.symm) far with e | ⟨j, _, e⟩
      · simp [e, antipode, hki] at same
      · by_cases hkj : k = j
        · subst j
          exact e
        · simp [e, mate, hki, hkj] at same
  refine ⟨u, hu, fun y hy => ?_⟩
  rw [← paired]
  exact marks y hy

end CubeLayer
