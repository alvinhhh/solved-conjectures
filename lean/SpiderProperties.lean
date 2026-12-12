import SpiderArmsInterface
import SpiderFort
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum

/-! Attaching labelled paths to a stem. See §1 of wang-spider-threshold/PROOF.md.
Positions are zero-based, so the point at distance one has the stem as predecessor. -/

open SimpleGraph

namespace Spider

variable {S : Type} {A : S → Type} {d : ∀ s, A s → ℕ} {H : SimpleGraph S}

private def stemInclusion (d : ∀ s, A s → ℕ) (H : SimpleGraph S) : H →g armGraph d H where
  toFun := stemV d
  map_rel' := fun e => ArmAdj.stem e

theorem armGraph_connected (d : ∀ s, A s → ℕ) (hc : H.Connected) :
    (armGraph d H).Connected := by
  obtain ⟨r⟩ := hc.nonempty
  refine (connected_iff_exists_forall_reachable _).mpr ⟨stemV d r, ?_⟩
  rintro (s | ⟨s, a, ⟨n, hn⟩⟩)
  · exact (hc r s).map (stemInclusion d H)
  · apply ((hc r s).map (stemInclusion d H)).trans
    induction n with
    | zero => exact Adj.reachable (show (armGraph d H).Adj _ _ from ArmAdj.attach rfl)
    | succ n ih =>
      exact (ih (by omega)).trans
        (Adj.reachable (show (armGraph d H).Adj _ _ from ArmAdj.step (.inl rfl)))

private def armPred (d : ∀ s, A s → ℕ) (s : S) (a : A s) (i : Fin (d s a)) :
    ArmVertex d :=
  if i.val = 0 then stemV d s else armV d s a ⟨i.val - 1, by omega⟩

private theorem armPred_zero {s : S} {a : A s} {i : Fin (d s a)} (hi : i.val = 0) :
    armPred d s a i = stemV d s := ite_eq_left hi

private theorem armPred_step {s : S} {a : A s} {i j : Fin (d s a)}
    (h : j.val + 1 = i.val) : armPred d s a i = armV d s a j := by
  rw [armPred, ite_eq_right (show i.val ≠ 0 by omega)]
  exact congrArg (armV d s a) (Fin.ext (by simp [← h]))

private theorem armPred_adj (H : SimpleGraph S) (s : S) (a : A s) (i : Fin (d s a)) :
    (armGraph d H).Adj (armV d s a i) (armPred d s a i) := by
  unfold armPred
  split
  · exact ArmAdj.detach ‹_›
  · exact ArmAdj.step (.inr (by simp only; omega))

/-- Index edges by a stem edge or by the deeper endpoint on an arm. -/
private def armEdge (d : ∀ s, A s → ℕ) (H : SimpleGraph S) :
    H.edgeSet ⊕ (Σ s, Σ a, Fin (d s a)) → (armGraph d H).edgeSet
  | .inl e => (stemInclusion d H).mapEdgeSet e
  | .inr ⟨s, a, i⟩ => ⟨s(armV d s a i, armPred d s a i), armPred_adj H s a i⟩

private theorem armEdge_surjective (d : ∀ s, A s → ℕ) (H : SimpleGraph S) :
    Function.Surjective (armEdge d H) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    change ArmAdj d H x y at he
    cases he with
    | @stem s t h => exact ⟨.inl ⟨s(s, t), h⟩, rfl⟩
    | @attach s a i hi =>
      refine ⟨.inr ⟨s, a, i⟩, Subtype.ext ?_⟩
      change s(armV d s a i, armPred d s a i) = _
      rw [armPred_zero hi]
      exact Sym2.eq_swap
    | @detach s a i hi =>
      refine ⟨.inr ⟨s, a, i⟩, Subtype.ext ?_⟩
      change s(armV d s a i, armPred d s a i) = _
      rw [armPred_zero hi]
    | @step s a i j h =>
      rcases h with h | h
      · refine ⟨.inr ⟨s, a, j⟩, Subtype.ext ?_⟩
        change s(armV d s a j, armPred d s a j) = _
        rw [armPred_step h]
        exact Sym2.eq_swap
      · refine ⟨.inr ⟨s, a, i⟩, Subtype.ext ?_⟩
        change s(armV d s a i, armPred d s a i) = _
        rw [armPred_step h]

/-- Each arm vertex contributes at most one new edge. Connectivity supplies
the matching lower bound, even if some lengths are zero. -/
theorem armGraph_isTree [Finite S] [∀ s, Finite (A s)] (d : ∀ s, A s → ℕ)
    (ht : H.IsTree) : (armGraph d H).IsTree := by
  have hc := armGraph_connected d ht.connected
  refine isTree_iff_connected_and_card.mpr
    ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have h := Nat.card_le_card_of_surjective _ (armEdge_surjective d H)
  have hs := (isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_sum] at h
  change _ ≤ Nat.card (S ⊕ (Σ s, Σ a, Fin (d s a)))
  rw [Nat.card_sum]
  omega

/-- The original neighbors of a stem vertex and the first points of its arms
are disjoint and exhaust its neighborhood. -/
theorem degree_stemV (H : SimpleGraph S) (hd : ∀ s a, 0 < d s a) (s : S)
    [Fintype (A s)] [Fintype (H.neighborSet s)]
    [Fintype ((armGraph d H).neighborSet (stemV d s))] :
    (armGraph d H).degree (stemV d s) = H.degree s + Fintype.card (A s) := by
  let f : H.neighborSet s ⊕ A s → (armGraph d H).neighborSet (stemV d s) :=
    Sum.elim (fun t => ⟨stemV d t.val, ArmAdj.stem t.property⟩)
      (fun a => ⟨armV d s a ⟨0, hd s a⟩, ArmAdj.attach rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨t, ht⟩ | a) (⟨u, hu⟩ | b) e <;>
        cases e <;> rfl
    · rintro ⟨v, hv⟩
      change ArmAdj d H (stemV d s) v at hv
      cases hv with
      | @stem _ t h => exact ⟨.inl ⟨t, h⟩, rfl⟩
      | @attach _ a i hi =>
        refine ⟨.inr a, Subtype.ext ?_⟩
        exact congrArg (armV d s a) (Fin.ext hi.symm)
  rw [← card_neighborSet_eq_degree, ← Fintype.card_of_bijective hf,
    Fintype.card_sum, card_neighborSet_eq_degree]

private theorem arm_neighbor_cases {s : S} {a : A s} {i : Fin (d s a)} {v : ArmVertex d}
    (e : (armGraph d H).Adj (armV d s a i) v) :
    v = armPred d s a i ∨ ∃ j : Fin (d s a), i.val + 1 = j.val ∧ v = armV d s a j := by
  change ArmAdj d H (armV d s a i) v at e
  cases e with
  | detach hi => exact .inl (armPred_zero hi).symm
  | @step _ _ _ j h =>
    rcases h with h | h
    · exact .inr ⟨j, h, rfl⟩
    · exact .inl (armPred_step h).symm

/-- A final arm point has only its predecessor. Every other point has
both its predecessor and its successor, including at position zero. -/
theorem degree_armV (H : SimpleGraph S) (s : S) (a : A s) (i : Fin (d s a))
    [Fintype ((armGraph d H).neighborSet (armV d s a i))] :
    (armGraph d H).degree (armV d s a i) = if i.val + 1 = d s a then 1 else 2 := by
  classical
  split
  next h =>
    refine degree_eq_one_iff_existsUnique_adj.mpr
      ⟨_, armPred_adj H s a i, fun v e => ?_⟩
    rcases arm_neighbor_cases e with hp | ⟨j, hj, _⟩
    · exact hp
    · omega
  next h =>
    let k : Fin (d s a) := ⟨i.val + 1, by omega⟩
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_eq_two.mpr ⟨armPred d s a i, armV d s a k, ?_, ?_⟩
    · unfold armPred
      split
      · exact Sum.inl_ne_inr
      · intro he
        have he' := congrArg (fun v : ArmVertex d =>
          Sum.elim (fun _ => 0) (fun p => p.2.2.val) v) he
        change i.val - 1 = i.val + 1 at he'
        omega
    · ext v
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro e
        rcases arm_neighbor_cases e with hp | ⟨j, hj, rfl⟩
        · exact .inl hp
        · exact .inr (congrArg (armV d s a) (Fin.ext hj.symm))
      · rintro (rfl | rfl)
        · exact armPred_adj H s a i
        · exact ArmAdj.step (.inl rfl)

theorem degree_armV_eq_one_iff (H : SimpleGraph S) (s : S) (a : A s) (i : Fin (d s a))
    [Fintype ((armGraph d H).neighborSet (armV d s a i))] :
    (armGraph d H).degree (armV d s a i) = 1 ↔ i.val + 1 = d s a := by
  rw [degree_armV]
  split <;> simp_all

section Finite
open scoped Classical
variable [Fintype S] [∀ s, Fintype (A s)]

/-- Order of the constructed graph, with lengths measured in edges. -/
theorem card_armVertex (d : ∀ s, A s → ℕ) :
    Fintype.card (ArmVertex d) = Fintype.card S + ∑ s, ∑ a, d s a := by
  simp only [ArmVertex, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]

variable [H.LocallyFinite]

/-- Each labelled arm gives one leaf, even when several arms have equal length. -/
noncomputable def armGraphLeafEquiv (hd : ∀ s a, 0 < d s a)
    (h₂ : ∀ s, 2 ≤ H.degree s + Fintype.card (A s)) :
    Sigma A ≃ {v : ArmVertex d // (armGraph d H).degree v = 1} := by
  let last : ∀ s a, Fin (d s a) := fun s a => ⟨d s a - 1, Nat.sub_lt (hd s a) Nat.one_pos⟩
  let f : Sigma A → {v : ArmVertex d // (armGraph d H).degree v = 1} := fun ⟨s, a⟩ =>
    ⟨armV d s a (last s a), (degree_armV_eq_one_iff H s a _).mpr
      (Nat.sub_add_cancel (hd s a))⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨s, a⟩ ⟨t, b⟩ e
    cases e
    rfl
  · rintro ⟨s | ⟨s, a, i⟩, h⟩
    · have he := degree_stemV H hd s
      exact (Nat.not_succ_le_self 1 ((h₂ s).trans_eq (he.symm.trans h))).elim
    · have hi := (degree_armV_eq_one_iff H s a i).mp h
      refine ⟨⟨s, a⟩, Subtype.ext ?_⟩
      exact congrArg (armV d s a) (Fin.ext (show d s a - 1 = i.val by omega))

theorem card_armGraph_leaves (hd : ∀ s a, 0 < d s a)
    (h₂ : ∀ s, 2 ≤ H.degree s + Fintype.card (A s)) :
    Fintype.card {v : ArmVertex d // (armGraph d H).degree v = 1} = Fintype.card (Sigma A) :=
  Fintype.card_congr (armGraphLeafEquiv hd h₂).symm

/-- In particular, connected zero forcing sets include every stem vertex
when all stem vertices are branch vertices in the constructed tree. -/
theorem Good.containsStem_of_degree_ge_three {B : Set (ArmVertex d)}
    (hg : Good (armGraph d H) B) (ht : H.IsTree) (hd : ∀ s a, 0 < d s a)
    (h₃ : ∀ s, 3 ≤ H.degree s + Fintype.card (A s)) : ContainsStem d B := by
  intro s
  apply hg.mem_of_degree_ge_three (armGraph_isTree d ht).isAcyclic
  rw [degree_stemV H hd]
  exact h₃ s

end Finite

#print axioms armGraph_connected
#print axioms armGraph_isTree
#print axioms degree_stemV
#print axioms degree_armV
#print axioms degree_armV_eq_one_iff
#print axioms card_armVertex
#print axioms armGraphLeafEquiv
#print axioms card_armGraph_leaves
#print axioms Good.containsStem_of_degree_ge_three

end Spider
