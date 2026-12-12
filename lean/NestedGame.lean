import NestedSite

/-! An online reply can depend on the entire replacement history. Pair tests alone suffice for failure. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


def PairTest (d : Metric X) (r : ℕ) (N C : Finset X) : Prop :=
  ∀ u ∈ N, ∀ v ∈ N, u ≠ v → ∃ c ∈ C, d.d u c ≤ r*d.d u v ∨ d.d v c ≤ r*d.d u v

def Swap (N E : Finset X) : Prop :=
  ∃ u ∈ N, ∃ v ∉ N, E = insert v (N.erase u)

/-- The current population comes first. The list contains all previous
populations, most recent first. -/
inductive History (k : ℕ) : Finset X → List (Finset X) → Prop where
  | start {N : Finset X} : N.card = 2*k → History k N []
  | next {N E : Finset X} {l} : History k N l → Swap N E → History k E (N :: l)

abbrev Rule (X : Type) := Finset X → List (Finset X) → Finset X

def Wins (d : Metric X) (r k : ℕ) (P : Rule X) : Prop :=
  ∀ N l, History k N l → (P N l).card = k ∧ PairTest d r N (P N l) ∧
    ∀ E, Swap N E → (P E (N :: l) \ P N l).card ≤ 1

theorem History.size {k : ℕ} {N : Finset X} {l} (h : History k N l) : N.card = 2*k := by
  induction h with
  | start a => exact a
  | next a step ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := step
    rw [card_insert_of_notMem (fun h => hv (mem_of_mem_erase h)),card_erase_of_mem hu]
    have pos := card_pos.mpr (nonempty_of_ne_empty (ne_empty_of_mem hu))
    omega

variable [Fintype I]

def population (Q : Finset X) (A : Finset (I × Bool)) : Finset (Site X I) :=
  (Q.image Sum.inl ∪ (univ : Finset (I × Bool)).image (fun p => Sum.inr (p,false))) ∪
    A.image (fun p => Sum.inr (p,true))

variable {Q : Finset X} {A : Finset (I × Bool)} {x : X} {p : I × Bool}

theorem in_target : (Sum.inl x : Site X I) ∈ population Q A ↔ x ∈ Q := by
  simp [population]

theorem in_remote {b : Bool} :
    (Sum.inr (p,b) : Site X I) ∈ population Q A ↔ b = false ∨ p ∈ A := by
  cases b <;> simp [population]

theorem initial_count [Fintype X] (even : Fintype.card X % 2 = 0) :
    (population (univ : Finset X) (∅ : Finset (I × Bool))).card =
      2 * (Fintype.card I + Fintype.card X/2) := by
  let f := fun p : I × Bool => (Sum.inr (p,false) : Site X I)
  let g := fun x : X => (Sum.inl x : Site X I)
  have dis : Disjoint (univ.image g) (univ.image f) := by
    simp [disjoint_left,g,f]
  have fi : Function.Injective f := fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1
  have gi : Function.Injective g := fun _ _ h => Sum.inl.inj h
  unfold population
  rw [image_empty,union_empty]
  change (univ.image g ∪ univ.image f).card = _
  rw [card_union_of_disjoint dis,card_image_of_injective _ gi,card_image_of_injective _ fi,
    card_univ,card_univ,Fintype.card_prod,Fintype.card_bool]
  omega

theorem swap_remote (hx : x ∈ Q) (hp : p ∉ A) :
    Swap (population Q A) (population (Q.erase x) (insert p A)) := by
  refine ⟨.inl x,in_target.mpr hx,.inr (p,true),by simp [in_remote,hp],?_⟩
  ext z
  rcases z with y|⟨z,b⟩
  · simp [in_target]
  cases b <;> simp [in_remote]

def targetsIn (C : Finset (Site X I)) [Fintype X] : Finset X :=
  univ.filter (fun x => Sum.inl x ∈ C)

def used (C : Finset (Site X I)) : Finset (I × Bool) :=
  univ.filter (fun p => ∃ z ∈ C, side z = some p)

theorem project (C : Finset (Site X I)) : RemoteState.Projects side C (used C) :=
  fun _ => by simp [used]

omit [Fintype I] in
theorem target_size [Fintype X] (C : Finset (Site X I)) :
    (targetsIn C).card ≤ (RemoteState.targetCenters side C).card := by
  let g := fun x : X => (Sum.inl x : Site X I)
  have gi : Function.Injective g := fun _ _ h => Sum.inl.inj h
  have sub : (targetsIn C).image g ⊆ RemoteState.targetCenters side C := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
  exact (card_image_of_injective _ gi).symm.le.trans (card_le_card sub)

omit [Fintype I] in
theorem targets_shrink [Fintype X] {C E : Finset (Site X I)}
    (sub : RemoteState.targetCenters side E ⊆ RemoteState.targetCenters side C) :
    targetsIn E ⊆ targetsIn C := by
  intro z hz
  have h := sub (show Sum.inl z ∈ RemoteState.targetCenters side E from
    mem_filter.mpr ⟨(mem_filter.mp hz).2,rfl⟩)
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).1⟩

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.PairTest
#print axioms ReplacementPF.Nested.Swap
#print axioms ReplacementPF.Nested.History
#print axioms ReplacementPF.Nested.Rule
#print axioms ReplacementPF.Nested.Wins
#print axioms ReplacementPF.Nested.History.size
#print axioms ReplacementPF.Nested.population
#print axioms ReplacementPF.Nested.in_target
#print axioms ReplacementPF.Nested.in_remote
#print axioms ReplacementPF.Nested.initial_count
#print axioms ReplacementPF.Nested.swap_remote
#print axioms ReplacementPF.Nested.targetsIn
#print axioms ReplacementPF.Nested.used
#print axioms ReplacementPF.Nested.project
#print axioms ReplacementPF.Nested.target_size
#print axioms ReplacementPF.Nested.targets_shrink
