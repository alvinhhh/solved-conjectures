import SpiderCount
import SpiderProperties

/-!
# Isomorphisms of graphs with arms

Relabel the stems and each family of arms, retaining the distance from the
stem. For a connected stem of order at most two, the nested multiset of
lengths supplies all the relabellings needed.
-/

namespace Spider

open SimpleGraph

variable {S S' : Type} {A : S → Type} {A' : S' → Type}
  {d : ∀ s, A s → ℕ} {d' : ∀ s, A' s → ℕ}
  {H : SimpleGraph S} {H' : SimpleGraph S'}

section Transport

variable (e : H ≃g H') (f : ∀ s, A s ≃ A' (e s))
  (hl : ∀ s a, d s a = d' (e s) (f s a))

/-- Reindex both dependent sums and transport each position along the
corresponding equality of lengths. -/
def armVertexEquiv : ArmVertex d ≃ ArmVertex d' :=
  Equiv.sumCongr e.toEquiv
    (Equiv.sigmaCongr e.toEquiv fun s =>
      Equiv.sigmaCongr (f s) fun a => finCongr (hl s a))

private theorem armVertexEquiv_adj {x y : ArmVertex d} (h : ArmAdj d H x y) :
    ArmAdj d' H' (armVertexEquiv e f hl x) (armVertexEquiv e f hl y) := by
  cases h with
  | stem h => exact .stem (e.map_adj_iff.mpr h)
  | attach h => exact .attach h
  | detach h => exact .detach h
  | step h => exact .step h

private theorem armVertexEquiv_symm_adj {x y : ArmVertex d'} (h : ArmAdj d' H' x y) :
    ArmAdj d H ((armVertexEquiv e f hl).symm x) ((armVertexEquiv e f hl).symm y) := by
  let E := armVertexEquiv e f hl
  have hs (s : S) : E.symm (stemV d' (e s)) = stemV d s :=
    E.symm_apply_apply (stemV d s)
  have ha (s : S) (a : A s) (j : Fin (d' (e s) (f s a))) :
      E.symm (armV d' (e s) (f s a) j) = armV d s a (Fin.cast (hl s a).symm j) := by
    apply E.symm_apply_eq.mpr
    rfl
  change ArmAdj d H (E.symm x) (E.symm y)
  cases h with
  | @stem s t h =>
    obtain ⟨u, rfl⟩ := e.surjective s
    obtain ⟨v, rfl⟩ := e.surjective t
    rw [hs, hs]
    exact .stem (e.map_adj_iff.mp h)
  | @attach s a i h =>
    obtain ⟨u, rfl⟩ := e.surjective s
    obtain ⟨b, rfl⟩ := (f u).surjective a
    rw [hs, ha]
    exact .attach h
  | @detach s a i h =>
    obtain ⟨u, rfl⟩ := e.surjective s
    obtain ⟨b, rfl⟩ := (f u).surjective a
    rw [ha, hs]
    exact .detach h
  | @step s a i j h =>
    obtain ⟨u, rfl⟩ := e.surjective s
    obtain ⟨b, rfl⟩ := (f u).surjective a
    rw [ha, ha]
    exact .step h

/-- A stem isomorphism and length-preserving arm bijections extend to the whole graph. -/
def armGraphIso : armGraph d H ≃g armGraph d' H' where
  toEquiv := armVertexEquiv e f hl
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      have h' := armVertexEquiv_symm_adj e f hl
        (x := armVertexEquiv e f hl x) (y := armVertexEquiv e f hl y) h
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
      exact h'
    · exact armVertexEquiv_adj e f hl

@[simp] theorem armGraphIso_stemV (s : S) :
    armGraphIso e f hl (stemV d s) = stemV d' (e s) := rfl

@[simp] theorem armGraphIso_armV (s : S) (a : A s) (i : Fin (d s a)) :
    armGraphIso e f hl (armV d s a i) =
      armV d' (e s) (f s a) (Fin.cast (hl s a) i) := rfl

end Transport

/-- Equal multisets of values give a bijection preserving each value.
Each fibre is matched separately, allowing arbitrary multiplicity. -/
theorem exists_equiv_of_univ_map_eq {I J B : Type*} [Fintype I] [Fintype J]
    (p : I → B) (q : J → B) (h : Finset.univ.val.map p = Finset.univ.val.map q) :
    ∃ e : I ≃ J, ∀ i, p i = q (e i) := by
  classical
  have hc (b : B) : Fintype.card {i // p i = b} = Fintype.card {j // q j = b} := by
    have hb := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at hb
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := b)] at hb
    exact hb
  let m := fun b => Fintype.equivOfCardEq (hc b)
  exact ⟨Equiv.ofFiberEquiv m, fun i => (Equiv.ofFiberEquiv_map m i).symm⟩

section Finite
variable [Fintype S] [Fintype S'] [∀ s, Fintype (A s)] [∀ t, Fintype (A' t)]

/-- The outer multiset matches the stems, and the inner multisets match their arms. -/
theorem exists_arm_equivs_of_G_eq (h : G d = G d') :
    ∃ (e : S ≃ S') (f : ∀ s, A s ≃ A' (e s)), ∀ s a, d s a = d' (e s) (f s a) := by
  obtain ⟨e, he⟩ := exists_equiv_of_univ_map_eq
    (fun s => lengths (d s)) (fun t => lengths (d' t)) h
  have hmatch (s : S) := exists_equiv_of_univ_map_eq (d s) (d' (e s)) (he s)
  choose f hf using hmatch
  exact ⟨e, f, hf⟩

/-- A connected graph on at most two vertices contains every possible edge. -/
theorem adj_iff_ne_of_card_le_two (hc : H.Connected) (hn : Fintype.card S ≤ 2)
    (s t : S) : H.Adj s t ↔ s ≠ t := by
  classical
  refine ⟨fun h => h.ne, fun hst => ?_⟩
  have hr := (reachable_iff_reflTransGen s t).mp (hc s t)
  cases hr with
  | refl => exact (hst rfl).elim
  | @tail u _ _ hut =>
    have hus : u = s := by
      by_contra h
      have h₃ : ({u, s, t} : Finset S).card = 3 := by simp [h, hst, hut.ne]
      have hle := Finset.card_le_univ ({u, s, t} : Finset S)
      omega
    exact hus ▸ hut

/-- On connected stems of order at most two, any vertex bijection is an isomorphism. -/
def smallStemIso (hc : H.Connected) (hc' : H'.Connected)
    (hn : Fintype.card S ≤ 2) (e : S ≃ S') : H ≃g H' where
  toEquiv := e
  map_rel_iff' := by
    intro s t
    have hn' : Fintype.card S' ≤ 2 := (Fintype.card_congr e).symm.le.trans hn
    change H'.Adj (e s) (e t) ↔ H.Adj s t
    rw [adj_iff_ne_of_card_le_two hc' hn', adj_iff_ne_of_card_le_two hc hn]
    exact e.injective.ne_iff

/-- Equality of profiles suffices for isomorphism. The order bound transfers
to the second stem via the matching of the outer multiset. -/
theorem armGraph_iso_of_G_eq (hc : H.Connected) (hc' : H'.Connected)
    (hn : Fintype.card S ≤ 2) (h : G d = G d') :
    Nonempty (armGraph d H ≃g armGraph d' H') := by
  obtain ⟨e, f, hf⟩ := exists_arm_equivs_of_G_eq h
  exact ⟨armGraphIso (smallStemIso hc hc' hn e) f hf⟩

end Finite


section Branches

open scoped Classical
variable [Fintype S] [Fintype S'] [∀ s, Fintype (A s)] [∀ t, Fintype (A' t)]

/-- When every stem vertex branches, the stems are exactly the vertices
of degree at least three. This uses the actual degrees in the full graph. -/
noncomputable def stemBranchEquiv
    (h₃ : ∀ s, 3 ≤ (armGraph d H).degree (stemV d s)) :
    S ≃ {v : ArmVertex d // 3 ≤ (armGraph d H).degree v} := by
  refine Equiv.ofBijective (fun s => ⟨stemV d s, h₃ s⟩) ⟨?_, ?_⟩
  · intro s t h
    exact Sum.inl.inj (congrArg Subtype.val h)
  · rintro ⟨s | ⟨s, a, i⟩, hv⟩
    · exact ⟨s, rfl⟩
    · change 3 ≤ (armGraph d H).degree (armV d s a i) at hv
      rw [degree_armV] at hv
      split at hv <;> omega

/-- An isomorphism preserves the number of stems when all stems branch. -/
theorem card_stem_eq_of_armGraph_iso
    (h₃ : ∀ s, 3 ≤ (armGraph d H).degree (stemV d s))
    (h₃' : ∀ t, 3 ≤ (armGraph d' H').degree (stemV d' t))
    (e : armGraph d H ≃g armGraph d' H') :
    Fintype.card S = Fintype.card S' := by
  apply Fintype.card_congr
  refine (stemBranchEquiv h₃).trans (Equiv.trans ?_ (stemBranchEquiv h₃').symm)
  apply Equiv.subtypeEquiv e.toEquiv
  intro v
  change (3 ≤ (armGraph d H).degree v) ↔ (3 ≤ (armGraph d' H').degree (e v))
  rw [e.degree_eq]

/-- The one-stem and two-stem constructions are distinct when all their
stem vertices have degree at least three. -/
theorem one_two_armGraph_not_iso
    (h₁ : Fintype.card S = 1) (h₂ : Fintype.card S' = 2)
    (h₃ : ∀ s, 3 ≤ (armGraph d H).degree (stemV d s))
    (h₃' : ∀ t, 3 ≤ (armGraph d' H').degree (stemV d' t)) :
    ¬ Nonempty (armGraph d H ≃g armGraph d' H') := by
  rintro ⟨e⟩
  have h := card_stem_eq_of_armGraph_iso h₃ h₃' e
  omega

end Branches

end Spider
