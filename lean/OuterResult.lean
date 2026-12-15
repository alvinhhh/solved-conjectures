import OuterMetric

open SimpleGraph

namespace PeripheralCut

variable {A : Type} {f : A → Tag}

theorem metric (hf : Function.Surjective f) :
    (graph f).ediam = 4 ∧
      ∀ v, (graph f).eccent v = (graph f).ediam ↔ ∃ a : A, v = .inl a := by
  obtain ⟨a, _⟩ := hf (true,0)
  have h : (graph f).ediam = 4 :=
    le_antisymm (diameter_le hf) ((opposite hf a).symm.le.trans eccent_le_ediam)
  refine ⟨h, ?_⟩
  rintro (b | x)
  · simp [h, opposite hf]
  · have hl := (inner_eccent hf x).trans_lt (show (3 : ENat) < 4 by decide)
    simp [h, hl.ne]

theorem terminal_set [DecidableEq A] [Fintype A] (hf : Function.Surjective f) :
    let P := Finset.univ.image (Sum.inl : A → Vertex A)
    P.card = Fintype.card A ∧
      (∀ v, v ∈ P ↔ (graph f).eccent v = (graph f).ediam) ∧
      ∀ S : Finset (Vertex A), S.card = Fintype.card A →
        (∀ v ∈ S, (graph f).eccent v = (graph f).ediam) → S = P := by
  intro P
  have hc : P.card = Fintype.card A :=
    (Finset.card_image_of_injective _ Sum.inl_injective).trans Finset.card_univ
  have hp (v : Vertex A) : v ∈ P ↔ (graph f).eccent v = (graph f).ediam := by
    simp only [P, Finset.mem_image, Finset.mem_univ, true_and, (metric hf).2]
    exact exists_congr fun _ => eq_comm
  refine ⟨hc, hp, fun S hcard hs => Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · exact fun v hv => (hp v).mpr (hs v hv)
  · exact hc.le.trans hcard.ge

theorem tag_map (k : ℕ) (hk : 6 ≤ k) :
    ∃ f : Fin k → Tag, Function.Surjective f := by
  let e : Tag ≃ Fin 6 := Fintype.equivFinOfCardEq (by decide)
  let i : Tag → Fin k := fun t => (e t).castLE hk
  have hi : Function.Injective i := by
    intro x y h
    exact e.injective (Fin.ext (congrArg (fun j : Fin k => j.val) h))
  exact ⟨Function.invFun i, (Function.leftInverse_invFun hi).surjective⟩

end PeripheralCut

#print axioms PeripheralCut.metric
#print axioms PeripheralCut.terminal_set
#print axioms PeripheralCut.tag_map
