import WalkVolume

/-! A canonical three-edge subdivision, with one interior vertex per oriented edge. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α]

/-- Embed the original graph in the left summand. -/
def copyGraph (F : Graph α) : Graph (Sum α (α × α)) where
  V := F.V.image Sum.inl
  N := fun
    | .inl v => (F.N v).image Sum.inl
    | .inr _ => ∅
  sub := by
    rintro (v | e) x hx
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨u, F.sub v hu, rfl⟩
    · simp at hx
  flip := by
    rintro (v | e) x hx
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨v, F.flip hu, rfl⟩
    · simp at hx
  loop := by
    rintro (v | e)
    · simp [F.loop]
    · simp

/-- The first interior vertex on the path from one original vertex to another. -/
def edgeLabel : Sum α (α × α) → Sum α (α × α) → Sum α (α × α)
  | .inl v, .inl u => .inr (v, u)
  | x, _ => x

/-- Replace each edge vu by the path v, (v,u), (u,v), u. -/
def subdivide (F : Graph α) : Graph (Sum α (α × α)) where
  V := F.copyGraph.V ∪ F.V.biUnion (fun v => (F.N v).image fun u => Sum.inr (v, u))
  N := fun
    | .inl v => (F.N v).image fun u => Sum.inr (v, u)
    | .inr (v, u) => if u ∈ F.N v then {.inl v, .inr (u, v)} else ∅
  sub := by
    rintro (v | ⟨v, u⟩) x hx
    · obtain ⟨w, hw, _⟩ := mem_image.mp hx
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨v, F.mem_of_adj hw, hx⟩))
    · by_cases h : u ∈ F.N v
      · simp [h] at hx
        rcases hx with rfl | rfl
        · exact mem_union.mpr (.inl (mem_image.mpr ⟨v, F.mem_of_adj h, rfl⟩))
        · exact mem_union.mpr (.inr (mem_biUnion.mpr
            ⟨u, F.sub v h, mem_image.mpr ⟨v, F.flip h, rfl⟩⟩))
      · simp [h] at hx
  flip := by
    rintro (v | ⟨v, u⟩) x hx
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      simp [hu]
    · by_cases h : u ∈ F.N v
      · simp [h] at hx
        rcases hx with rfl | rfl
        · exact mem_image.mpr ⟨u, h, rfl⟩
        · simp [F.flip h]
      · simp [h] at hx
  loop := by
    rintro (v | ⟨v, u⟩)
    · simp
    · by_cases h : u ∈ F.N v
      · simp [h, F.adj_ne h]
      · simp [h]

private lemma copy_edge {F : Graph α} {x y : Sum α (α × α)} (h : y ∈ F.copyGraph.N x) :
    ∃ v u, u ∈ F.N v ∧ x = .inl v ∧ y = .inl u := by
  cases x with
  | inl v =>
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact ⟨v, u, hu, rfl, rfl⟩
  | inr e => simp [copyGraph] at h

theorem canonical_subdivision (F : Graph α) :
    ThreeSubdivision F.subdivide F.copyGraph edgeLabel := by
  have pair {v u : α} (h : u ∈ F.N v) :
      F.subdivide.N (.inr (v, u)) = {.inl v, .inr (u, v)} := by
    simp [subdivide, h]
  refine ⟨fun _ hx => mem_union.mpr (.inl hx), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨v, u, hu, rfl, rfl⟩ := copy_edge h
    exact mem_image.mpr ⟨u, hu, rfl⟩
  · intro x y h
    obtain ⟨v, u, hu, rfl, rfl⟩ := copy_edge h
    rw [endPort, edgeLabel, prev_eq (by simp) (pair hu)]
    have rev : F.subdivide.N (.inr (u, v)) = {.inr (v, u), .inl u} := by
      rw [pair (F.flip hu)]
      ext z
      simp [or_comm]
    exact prev_eq (by simp) rev
  · intro x y h
    obtain ⟨v, u, hu, rfl, rfl⟩ := copy_edge h
    exact degree_pair (by simp) (pair hu)
  · intro x y h
    obtain ⟨v, u, _, rfl, rfl⟩ := copy_edge h
    simp [edgeLabel, copyGraph]
  · intro x y h
    obtain ⟨v, u, hu, rfl, rfl⟩ := copy_edge h
    exact pair hu
  · intro x y w z h k he
    obtain ⟨v, u, _, rfl, rfl⟩ := copy_edge h
    obtain ⟨a, b, _, rfl, rfl⟩ := copy_edge k
    simpa [edgeLabel] using he
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact .inl hx
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact .inr ⟨.inl v, .inl u, mem_image.mpr ⟨u, hu, rfl⟩, rfl⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    change (F.N v).image (edgeLabel (.inl v) ∘ Sum.inl) =
      ((F.N v).image Sum.inl).image (edgeLabel (.inl v))
    rw [image_image]

end WalkExtrema.Graph
