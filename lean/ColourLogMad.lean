import ColourLogMain

/-! `MadLE` agrees with the usual maximum average degree. -/
namespace ColourFormal
open Classical
variable {V C : Type*}

/-- Maximum average degree: supremum of `2|E(H)|/|V(H)|` over nonempty subgraphs `H`. -/
noncomputable def mad (G : SimpleGraph V) : ℝ :=
  sSup {x : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
    x = 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ)}

theorem madLE_iff [Fintype V] [Nonempty V] (G : SimpleGraph V) (q : ℝ) :
    MadLE G q ↔ mad G ≤ q := by
  have hfin : {x : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
      x = 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ)}.Finite := by
    refine (Set.finite_range fun H : G.Subgraph =>
      2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ)).subset ?_
    rintro x ⟨H, _, rfl⟩
    exact ⟨H, rfl⟩
  constructor
  · intro h
    refine csSup_le ⟨_, ⊤, ?_, rfl⟩ ?_
    · exact ⟨Classical.arbitrary V, by simp⟩
    · rintro x ⟨H, hH, rfl⟩; exact h H hH
  · intro h H hH
    exact (le_csSup hfin.bddAbove ⟨H, hH, rfl⟩).trans h

/-- The main theorem with `mad` as a number and lists of exactly six colours. -/
theorem six_list_recolouring [Fintype V] [Nonempty V] (G : SimpleGraph V) (L : V → Finset C)
    {ε : ℝ} (hε : 0 < ε) (hmad : mad G ≤ 15 / 4 - ε) (hL : ∀ v, (L v).card = 6) (α β : V → C)
    (hα : IsListColouring G L α) (hβ : IsListColouring G L β) :
    ∃ m c, IsRecolouring G L α β m c ∧
      (∀ v, (recolourings m c v : ℝ) ≤ polyBound ε) ∧
      (m : ℝ) ≤ polyBound ε * Fintype.card V := by
  obtain ⟨m, c, hc, hn⟩ := list_recolouring G L hε ((madLE_iff G _).mpr hmad)
    (fun v => (hL v).ge) α β hα hβ
  refine ⟨m, c, hc, hn, ?_⟩
  have h1 : (m : ℝ) = ∑ v, (recolourings m c v : ℝ) := by exact_mod_cast hc.length
  rw [h1]
  refine (Finset.sum_le_sum fun v _ => hn v).trans ?_
  simp [mul_comm]

end ColourFormal

#print axioms ColourFormal.mad
#print axioms ColourFormal.madLE_iff
#print axioms ColourFormal.six_list_recolouring
