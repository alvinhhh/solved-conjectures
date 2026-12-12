import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Preorder.Finite

/-! Connected zero forcing and obstructions from vertex deletion. -/

open SimpleGraph Set Relation

namespace Spider

variable {V U : Type*}

/-- One blue vertex colors its unique white neighbor. -/
def Forces (G : SimpleGraph V) (B B' : Set V) : Prop :=
  ∃ x ∈ B, ∃ y, (y ∉ B ∧ G.Adj x y) ∧
    (∀ z, z ∉ B ∧ G.Adj x z → z = y) ∧ B' = insert y B

/-- Some finite sequence of legal forces colors every vertex. -/
def Successful (G : SimpleGraph V) (B : Set V) : Prop :=
  ReflTransGen (Forces G) B univ

/-- A connected zero forcing set. -/
def Good (G : SimpleGraph V) (B : Set V) : Prop :=
  (G.induce B).Connected ∧ Successful G B

variable {G : SimpleGraph V} {H : SimpleGraph U} {B C : Set V}

theorem Forces.subset (h : Forces G B C) : B ⊆ C := by
  obtain ⟨_, _, y, _, _, rfl⟩ := h
  exact subset_insert y B

theorem subset_of_forces (h : ReflTransGen (Forces G) B C) : B ⊆ C := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ step ih => exact ih.trans step.subset

/-- The first force into any initially white nonempty set has a unique target there. -/
theorem Successful.existsUnique (h : Successful G B) (W : Set V)
    (hne : W.Nonempty) (hd : Disjoint W B) :
    ∃ x, x ∉ W ∧ ∃! y, y ∈ W ∧ G.Adj x y := by
  by_contra hnone
  have keep : ∀ {D}, ReflTransGen (Forces G) B D → Disjoint W D := by
    intro D steps
    induction steps with
    | refl => exact hd
    | tail _ step ih =>
      obtain ⟨x, hx, y, ⟨_, hxy⟩, hu, rfl⟩ := step
      have hw : y ∉ W := fun hy ↦ hnone ⟨x, fun h' ↦ disjoint_left.mp ih h' hx,
        y, ⟨hy, hxy⟩, fun z hz ↦ hu z ⟨disjoint_left.mp ih hz.1, hz.2⟩⟩
      exact disjoint_left.mpr fun z hz hin ↦
        (mem_insert_iff.mp hin).elim (fun he ↦ hw (he ▸ hz)) (disjoint_left.mp ih hz)
  obtain ⟨w, hw⟩ := hne
  exact disjoint_left.mp (keep h) hw (mem_univ w)

/-- The empty graph accepts the empty seed, so nonemptiness of the ambient type matters. -/
theorem Successful.nonempty [Nonempty V] (h : Successful G B) : B.Nonempty := by
  by_contra he
  obtain ⟨x, hx, _⟩ := h.existsUnique univ univ_nonempty
    (disjoint_left.mpr fun y _ hy ↦ he ⟨y, hy⟩)
  exact hx (mem_univ x)

theorem Good.nonempty (h : Good G B) : B.Nonempty :=
  nonempty_coe_sort.mp h.1.nonempty

/-- On a finite graph it suffices to rule out every fort disjoint from the seed. -/
theorem successful_iff [Finite V] :
    Successful G B ↔ ∀ W : Set V, W.Nonempty → Disjoint W B →
      ∃ x, x ∉ W ∧ ∃! y, y ∈ W ∧ G.Adj x y := by
  refine ⟨Successful.existsUnique, fun h ↦ ?_⟩
  classical
  let S := {D | ReflTransGen (Forces G) B D}
  obtain ⟨D, hD, hmax⟩ := (Set.toFinite S).exists_maximal ⟨B, ReflTransGen.refl⟩
  have steps : ReflTransGen (Forces G) B D := hD
  suffices D = univ by rw [Successful, ← this]; exact steps
  apply eq_univ_of_forall
  intro w
  by_contra hw
  obtain ⟨x, hx, y, hy, hu⟩ := h Dᶜ ⟨w, hw⟩
    (disjoint_left.mpr fun _ hn hb ↦ hn (subset_of_forces steps hb))
  have step : Forces G D (insert y D) :=
    ⟨x, not_not.mp hx, y, hy, hu, rfl⟩
  exact hy.1 (hmax (steps.tail step) step.subset (mem_insert y D))

theorem Successful.mono [Finite V] (h : Successful G B) (hBC : B ⊆ C) :
    Successful G C :=
  successful_iff.mpr fun W hW hd ↦ h.existsUnique W hW (hd.mono_right hBC)

theorem Good.successful (h : Good G B) : Successful G B := h.2

theorem Good.connected (h : Good G B) : (G.induce B).Connected := h.1

/-- Relabeling preserves the step itself, including the identity of its target. -/
theorem Forces.map (h : Forces G B C) (e : G ≃g H) : Forces H (e '' B) (e '' C) := by
  obtain ⟨x, hx, y, ⟨hy, hxy⟩, hu, rfl⟩ := h
  refine ⟨e x, mem_image_of_mem e hx, e y,
    ⟨fun hem ↦ hy ((e.toEquiv.injective.mem_set_image).mp hem), (e.map_adj_iff).mpr hxy⟩,
    ?_, image_insert_eq⟩
  intro z hz
  obtain ⟨w, rfl⟩ := e.toEquiv.surjective z
  exact congrArg e (hu w ⟨fun hw ↦ hz.1 (mem_image_of_mem e hw), e.map_adj_iff.mp hz.2⟩)

theorem Successful.map (h : Successful G B) (e : G ≃g H) : Successful H (e '' B) := by
  have hm : ReflTransGen (Forces H) (e '' B) (e '' univ) :=
    ReflTransGen.lift (Set.image e) (fun _ _ step ↦ Forces.map step e) _ _ h
  have he : e '' univ = univ := image_univ_of_surjective e.toEquiv.surjective
  rwa [he] at hm

theorem successful_iff_iso (e : G ≃g H) :
    Successful G B ↔ Successful H (e '' B) := by
  refine ⟨fun h ↦ h.map e, fun h ↦ ?_⟩
  simpa [image_image] using h.map e.symm

theorem good_iff_iso (e : G ≃g H) :
    Good G B ↔ Good H (e '' B) :=
  and_congr (e.induce (e.toEquiv.injective.injOn.bijOn_image (s := B))).connected_iff
    (successful_iff_iso e)

theorem Good.map (h : Good G B) (e : G ≃g H) : Good H (e '' B) :=
  (good_iff_iso e).mp h

/-- All edges leaving the set end at the same vertex. -/
def BoundaryAt (G : SimpleGraph V) (v : V) (A : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∉ A → y ∈ A → G.Adj x y → x = v

variable {v : V} {A D : Set V}

theorem BoundaryAt.union (ha : BoundaryAt G v A) (hd : BoundaryAt G v D) :
    BoundaryAt G v (A ∪ D) := by
  intro x y hx hy hxy
  exact hy.elim (fun h ↦ ha (fun hx' ↦ hx (.inl hx')) h hxy)
    (fun h ↦ hd (fun hx' ↦ hx (.inr hx')) h hxy)

theorem Successful.unique_entry (h : Successful G B) (ha : BoundaryAt G v A)
    (hne : A.Nonempty) (hd : Disjoint A B) :
    ∃! y, y ∈ A ∧ G.Adj v y := by
  obtain ⟨x, hx, y, hy, hu⟩ := h.existsUnique A hne hd
  obtain rfl := ha hx hy.1 hy.2
  exact ⟨y, hy, hu⟩

/-- At most one of two disjoint arms attached at the same vertex may be empty initially. -/
theorem Successful.hits_one (h : Successful G B) (ha : BoundaryAt G v A)
    (hd : BoundaryAt G v D) (hna : A.Nonempty) (hnd : D.Nonempty)
    (sep : Disjoint A D) : (A ∩ B).Nonempty ∨ (D ∩ B).Nonempty := by
  by_contra hn
  have da : Disjoint A B := disjoint_left.mpr fun x hx hb ↦ hn (.inl ⟨x, hx, hb⟩)
  have dd : Disjoint D B := disjoint_left.mpr fun x hx hb ↦ hn (.inr ⟨x, hx, hb⟩)
  obtain ⟨a, ⟨hma, hva⟩, _⟩ := h.unique_entry ha hna da
  obtain ⟨d, ⟨hmd, hvd⟩, _⟩ := h.unique_entry hd hnd dd
  have hu := h.unique_entry (ha.union hd) (hna.mono subset_union_left) (disjoint_union_left.mpr ⟨da, dd⟩)
  have he : a = d := hu.unique ⟨.inl hma, hva⟩ ⟨.inr hmd, hvd⟩
  exact disjoint_left.mp sep hma (he ▸ hmd)

/-- The vertices of one component after deleting `v`, viewed in the original graph. -/
def part (G : SimpleGraph V) (v : V) (c : (G.induce {v}ᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' c.supp

theorem boundaryAt_part (c : (G.induce {v}ᶜ).ConnectedComponent) :
    BoundaryAt G v (part G v c) := by
  intro x y hx hy hxy
  by_contra hne
  obtain ⟨z, hz, rfl⟩ := hy
  exact hx ⟨⟨x, hne⟩, c.mem_supp_of_adj_mem_supp hz hxy.symm, rfl⟩

theorem disjoint_part {c d : (G.induce {v}ᶜ).ConnectedComponent} (hne : c ≠ d) :
    Disjoint (part G v c) (part G v d) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  obtain rfl : y = x := Subtype.ext he
  exact hne (((c.mem_supp_iff _).mp hx).symm.trans ((d.mem_supp_iff _).mp hy))

/-- A connected seed avoiding `v` lies in just one component after deleting `v`. -/
theorem Good.subset_part (h : Good G B) (hv : v ∉ B) :
    ∃ c, B ⊆ part G v c := by
  have inc : B ⊆ {v}ᶜ := fun x hx he ↦ hv ((show x = v from he) ▸ hx)
  obtain ⟨b⟩ := h.connected.nonempty
  let f := (G.induceHomOfLE inc).toHom
  refine ⟨(G.induce {v}ᶜ).connectedComponentMk (f b), fun x hx ↦ ⟨f ⟨x, hx⟩, ?_, rfl⟩⟩
  exact ConnectedComponent.sound ((h.connected.preconnected ⟨x, hx⟩ b).map f)

/-- Removing a vertex outside a connected zero forcing set leaves at most two components. -/
theorem Good.card_components_le_two (h : Good G B) (hv : v ∉ B) :
    Nat.card (G.induce {v}ᶜ).ConnectedComponent ≤ 2 := by
  classical
  obtain ⟨c, hc⟩ := h.subset_part hv
  let K := (G.induce {v}ᶜ).ConnectedComponent
  have he : ∃ d : K, ∀ a : K, a = c ∨ a = d := by
    by_cases hother : ∃ d : K, d ≠ c
    · obtain ⟨d, hd⟩ := hother
      refine ⟨d, fun a ↦ ?_⟩
      by_contra! hn
      have hit := h.successful.hits_one (boundaryAt_part a) (boundaryAt_part d)
        (a.nonempty_supp.image Subtype.val) (d.nonempty_supp.image Subtype.val)
        (disjoint_part hn.2)
      rcases hit with ⟨x, hx, hb⟩ | ⟨x, hx, hb⟩
      · exact disjoint_left.mp (disjoint_part hn.1) hx (hc hb)
      · exact disjoint_left.mp (disjoint_part hd) hx (hc hb)
    · exact ⟨c, fun a ↦ .inl (Classical.byContradiction fun hn ↦ hother ⟨a, hn⟩)⟩
  obtain ⟨d, hd⟩ := he
  let f : Bool → K := fun t ↦ if t then c else d
  have hf : Function.Surjective f := by
    intro a
    rcases hd a with h₁ | h₂
    · exact ⟨true, h₁.symm⟩
    · exact ⟨false, h₂.symm⟩
  simpa only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] using
    Nat.card_le_card_of_surjective f hf

theorem Good.mem_of_three_components (h : Good G B)
    (hc : 3 ≤ Nat.card (G.induce {v}ᶜ).ConnectedComponent) : v ∈ B := by
  by_contra hv
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (hc.trans (h.card_components_le_two hv))

/-- In a forest, distinct neighbors of `v` are separated by deleting `v`. -/
theorem eq_of_adj_of_reachable_delete (ha : G.IsAcyclic) {x y : ({v}ᶜ : Set V)}
    (hx : G.Adj v x) (hy : G.Adj v y) (hr : (G.induce {v}ᶜ).Reachable x y) :
    x = y := by
  by_contra hne
  let H := G.deleteEdges {s(v, x.val)}
  let f : G.induce {v}ᶜ →g H := {
    toFun := Subtype.val
    map_rel' := by
      intro a b hab
      refine deleteEdges_adj.mpr ⟨hab, ?_⟩
      intro he
      rcases Sym2.eq_iff.mp (mem_singleton_iff.mp he) with h | h
      · exact a.property h.1
      · exact b.property h.2 }
  have hvy : H.Adj v y := by
    refine deleteEdges_adj.mpr ⟨hy, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (mem_singleton_iff.mp he) with h | h
    · exact hne (Subtype.ext h.2.symm)
    · exact hx.ne h.1
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha hx)
    (hvy.reachable.trans (hr.symm.map f))

theorem card_neighbors_le_components [Finite V] (ha : G.IsAcyclic) (v : V) :
    Nat.card (G.neighborSet v) ≤ Nat.card (G.induce {v}ᶜ).ConnectedComponent := by
  let incl : G.neighborSet v → ({v}ᶜ : Set V) :=
    fun x ↦ ⟨x.val, (G.mem_neighborSet v x.val |>.mp x.property).ne.symm⟩
  apply Nat.card_le_card_of_injective (fun x ↦ (G.induce {v}ᶜ).connectedComponentMk (incl x))
  intro x y he
  have hxy : incl x = incl y :=
    eq_of_adj_of_reachable_delete ha x.property y.property (ConnectedComponent.exact he)
  have hval := congrArg (fun z : ({v}ᶜ : Set V) ↦ z.val) hxy
  exact Subtype.ext hval

/-- Every branch vertex is in every connected zero forcing set of a finite forest. -/
theorem Good.mem_of_degree_ge_three [Finite V] [Fintype (G.neighborSet v)]
    (h : Good G B) (ha : G.IsAcyclic) (hv : 3 ≤ G.degree v) : v ∈ B := by
  apply h.mem_of_three_components
  apply le_trans _ (card_neighbors_le_components ha v)
  rwa [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

end Spider
