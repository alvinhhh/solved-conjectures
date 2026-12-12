import GrowingCore

/-! A radius within a factor 1.0001 of every competitor. -/
noncomputable section
namespace MovingCenters.Incremental

private theorem approxBall {X : Type*} {D : Dist X} {M : Set X}
    (h : ZeroAttained D M) (hm : M.Nonempty) (G : Finset X) :
    ∃ y : X, ∃ r : ℝ, y ∈ M ∧ 0 ≤ r ∧ (∀ i ∈ G, D.d y i ≤ r) ∧
      (G.Nonempty → ∀ z ∈ M, ∀ R : ℝ, 0 ≤ R → (∀ i ∈ G, D.d z i ≤ R) →
        r ≤ (10001 / 10000 : ℝ) * R) := by
  obtain ⟨a, ha⟩ := hm
  by_cases hg : G.Nonempty
  · let S : Set ℝ := {r | 0 ≤ r ∧ ∃ y ∈ M, ∀ i ∈ G, D.d y i ≤ r}
    have hs : S.Nonempty := by
      obtain ⟨j, _, hj⟩ := G.exists_max_image (D.d a) hg
      exact ⟨D.d a j, D.nonneg a j, a, ha, hj⟩
    have hb : ∀ r ∈ S, 0 ≤ r := fun _ hr => hr.1
    have hlow : 0 ≤ sInf S := le_csInf hs hb
    rcases hlow.eq_or_lt with he | hp
    · obtain ⟨x, hx⟩ := hg
      have small (ε : ℝ) (hε : 0 < ε) : ∃ r ∈ S, r < ε :=
        exists_lt_of_csInf_lt hs (he.symm.trans_lt hε)
      obtain ⟨y, hy, hxy⟩ := h x (by
        intro ε hε
        obtain ⟨r, ⟨_, z, hz, hzG⟩, hr⟩ := small ε hε
        exact ⟨z, hz, (D.symm x z).trans_lt ((hzG x hx).trans_lt hr)⟩)
      refine ⟨y, 0, hy, le_rfl, ?_, ?_⟩
      · intro i hi
        have hxi : D.d x i ≤ 0 := by
          by_contra hn
          obtain ⟨r, ⟨_, z, _, hzG⟩, hr⟩ :=
            small (D.d x i / 2) (by linarith only [hn])
          linarith only [D.tri x z i, D.symm x z, hzG x hx, hzG i hi, hr]
        linarith only [D.tri y x i, D.symm y x, hxy, hxi]
      · intro _ _ _ R hR _
        linarith only [hR]
    · obtain ⟨r, ⟨hr, y, hy, hyG⟩, hlt⟩ :=
        exists_lt_of_csInf_lt hs (show sInf S < (10001 / 10000 : ℝ) * sInf S by linarith only [hp])
      refine ⟨y, r, hy, hr, hyG, ?_⟩
      intro _ z hz R hR hzG
      have hle : sInf S ≤ R := csInf_le ⟨0, hb⟩ (show R ∈ S from ⟨hR, z, hz, hzG⟩)
      linarith only [hlt, hle]
  · exact ⟨a, 0, ha, le_rfl, fun i hi => (hg ⟨i, hi⟩).elim, fun hG => (hg hG).elim⟩

theorem tight_balls {X : Type*} {D : Dist X} {M : Set X}
    (h : ZeroAttained D M) (hm : M.Nonempty) : ∃ B : Balls D M, Tight B := by
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice (approxBall h hm)
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice hy
  refine ⟨⟨y, r, fun G => (hr G).1, fun G => (hr G).2.1,
    fun G => (hr G).2.2.1, ?_⟩, fun G => (hr G).2.2.2⟩
  intro G ne z hz R hR ht
  linarith only [hR,(hr G).2.2.2 ne z hz R hR ht]

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.tight_balls
