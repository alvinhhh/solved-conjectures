import SpiderDecomposition

open SimpleGraph

namespace Spider

/-- The arm graph uses small types. Relabel the finite tree, retaining
the original vertices both in the tip identification and in the forcing assertion. -/
theorem tree_armGraph_iso {V : Type*} {T : SimpleGraph V} [Finite V] (ht : T.IsTree)
    (hl : 5 ≤ Nat.card {v // Nat.card (T.neighborSet v) = 1}) :
    ∃ (S : Type) (A : S → Type) (d : ∀ s, A s → ℕ) (H : SimpleGraph S)
      (e : T ≃g armGraph d H) (L : Sigma A ≃ {v // Nat.card (T.neighborSet v) = 1})
      (pos : ∀ s a, 0 < d s a),
      Finite S ∧ Nonempty S ∧ H.IsTree ∧ (∀ s, Finite (A s)) ∧
      (∀ s a, e.symm (armV d s a ⟨d s a - 1, Nat.sub_lt (pos s a) Nat.one_pos⟩) =
        (L ⟨s,a⟩).val) ∧
      (∀ B, Good T B → ∀ s, e.symm (stemV d s) ∈ B) ∧
      (∀ B, Good (armGraph d H) B → ContainsStem d B) := by
  let := Fintype.ofFinite V
  let U := T.overFin (n := Fintype.card V) rfl
  let f : T ≃g U := T.overFinIso rfl
  let l : {v // Nat.card (U.neighborSet v) = 1} ≃ {v // Nat.card (T.neighborSet v) = 1} :=
    f.symm.toEquiv.subtypeEquiv fun v => by
      change Nat.card (U.neighborSet v) = 1 ↔ Nat.card (T.neighborSet (f.symm v)) = 1
      rw [Nat.card_congr (f.symm.mapNeighborSet v)]
  have hu := f.isTree_iff.mp ht
  obtain ⟨D⟩ := decompose_tree hu ((Nat.card_congr l).symm ▸ hl)
  let e := D.iso.symm.comp f
  refine ⟨D.S, D.A, D.d, U.induce D.S, e, D.leaves.trans l, D.pos, inferInstance,
    D.connected.nonempty, ⟨D.connected, hu.isAcyclic.induce D.S⟩, D.finiteA, ?_, ?_,
    fun _ h => D.containsStem h⟩
  · intro s a
    exact congrArg f.symm (D.tip_eq s a)
  · intro B h s
    have hs := D.containsStem (h.map e) s
    obtain ⟨x,hx,he⟩ := hs
    rw [← he, RelIso.symm_apply_apply]
    exact hx

end Spider

#print axioms Spider.tree_armGraph_iso
