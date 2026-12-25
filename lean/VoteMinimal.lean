import VoteModel

namespace RigidVote

variable {r : ℕ} {G : Game r}

/-- Replacing the distinguished voter by any absent cell preserves a win. -/
theorem Weighted.least (hw : Weighted G) : Least G := by
  obtain ⟨W, g, Q, _, _, hW, ha, hp⟩ := hw
  intro s p hps hs
  apply (ha _).mpr
  rw [Finset.sum_insert hps]
  have := (hp s).mp hs
  have := hW p
  omega

theorem Weighted.monotone (hw : Weighted G) {s t : Panel r} (hst : s ⊆ t) :
    (G.alone s → G.alone t) ∧ (G.plus s → G.plus t) ∧ (G.alone s → G.plus t) := by
  obtain ⟨W, g, Q, hg, _, hW, ha, hp⟩ := hw
  have hsum : (∑ p ∈ s, W p) ≤ ∑ p ∈ t, W p :=
    Finset.sum_le_sum_of_subset_of_nonneg hst (fun p _ _ => le_trans hg.le (hW p))
  rw [ha s, ha t, hp s, hp t]
  omega

/-- A smaller panel winning with the distinguished voter could replace
that voter by a missing cell and win without them, contradicting the swing. -/
theorem Weighted.minimal (hw : Weighted G) {s : Panel r} (hs : Swing G s) :
    MinimalWith G s := by
  refine ⟨hs.2, ?_, ?_⟩
  · intro t hts ht
    exact hs.1 ((hw.monotone hts).1 ht)
  · intro t hts ht
    obtain ⟨p, hps, hpt⟩ := Finset.not_subset.mp hts.2
    have hsub : insert p t ⊆ s := Finset.insert_subset hps hts.1
    exact hs.1 ((hw.monotone hsub).1 (hw.least t p hpt ht))

end RigidVote

#print axioms RigidVote.Weighted.least
#print axioms RigidVote.Weighted.monotone
#print axioms RigidVote.Weighted.minimal
