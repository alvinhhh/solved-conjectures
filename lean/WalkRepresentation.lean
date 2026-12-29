import WalkSkeleton
import WalkRegular

/-! Recover the original graph by subdividing each kernel edge twice. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {v u x : α}

/-- Each edge of F gives the path v, p v u, p u v, u in G.
The two neighborhood formulas specify all edges of G. -/
structure ThreeSubdivision (G F : Graph α) (p : α → α → α) : Prop where
  branches : F.V ⊆ G.V
  incident : ∀ v u, u ∈ F.N v → p v u ∈ G.N v
  endpoint : ∀ v u, u ∈ F.N v → G.endPort v (p v u) = u
  degree : ∀ v u, u ∈ F.N v → G.D (p v u) = 2
  interior : ∀ v u, u ∈ F.N v → p v u ∉ F.V
  neighbors : ∀ v u, u ∈ F.N v → G.N (p v u) = {v, p u v}
  injective : ∀ v u w z, u ∈ F.N v → z ∈ F.N w → p v u = p w z → v = w ∧ u = z
  cover : ∀ x ∈ G.V, x ∈ F.V ∨ ∃ v, ∃ u ∈ F.N v, p v u = x
  branch_neighbors : ∀ v ∈ F.V, G.N v = (F.N v).image (p v)

private lemma SimplePorts.port_exists (s : G.SimplePorts) (hu : u ∈ s.kernel.N v) :
    ∃ x ∈ G.N v, G.endPort v x = u := by
  have hd := (s.mem_kernel.mp (s.kernel.mem_of_adj hu)).2
  rw [s.kernel_N hd] at hu
  exact mem_image.mp hu

/-- The interior vertex next to v on the run to u. Defaults to v off the edge set. -/
def SimplePorts.portVertex (s : G.SimplePorts) (v u : α) : α :=
  if hu : u ∈ s.kernel.N v then Classical.choose (s.port_exists hu) else v

private lemma SimplePorts.portVertex_spec (s : G.SimplePorts) (hu : u ∈ s.kernel.N v) :
    s.portVertex v u ∈ G.N v ∧ G.endPort v (s.portVertex v u) = u := by
  rw [SimplePorts.portVertex, dite_eq_left hu]
  exact Classical.choose_spec (s.port_exists hu)

private lemma SimplePorts.portVertex_eq (s : G.SimplePorts) (hu : u ∈ s.kernel.N v)
    (hx : x ∈ G.N v) (he : G.endPort v x = u) : s.portVertex v u = x := by
  have hd := (s.mem_kernel.mp (s.kernel.mem_of_adj hu)).2
  obtain ⟨hp,he'⟩ := s.portVertex_spec hu
  exact s.unique v hd hp hx (he'.trans he.symm)

private lemma SimplePorts.portVertex_pair (s : G.SimplePorts) (hu : u ∈ s.kernel.N v) :
    G.D (s.portVertex v u) = 2 ∧ G.N (s.portVertex v u) = {v, s.portVertex u v} := by
  have hd := (s.mem_kernel.mp (s.kernel.mem_of_adj hu)).2
  obtain ⟨hx,he⟩ := s.portVertex_spec hu
  obtain ⟨y,hy,_,hp,_,_,_,hyu,he'⟩ := s.toRegularRuns.port hd hx
  rw [he] at hyu he'
  exact ⟨degree_pair hy.symm hp, by rw [s.portVertex_eq (s.kernel.flip hu) hyu he', hp]⟩

private lemma SimplePorts.incident_label (s : G.SimplePorts) (hv : v ∈ s.kernel.V)
    (hx : x ∈ G.N v) : ∃ u ∈ s.kernel.N v, s.portVertex v u = x := by
  have hu : G.endPort v x ∈ s.kernel.N v := by
    rw [s.kernel_N (s.mem_kernel.mp hv).2]
    exact mem_image.mpr ⟨x,hx,rfl⟩
  exact ⟨_,hu,s.portVertex_eq hu hx rfl⟩

private lemma SimplePorts.adjacent_branch (s : G.SimplePorts) (hd : G.D x = 2) :
    ∃ v ∈ s.kernel.V, x ∈ G.N v := by
  obtain ⟨y,z,hne,hp⟩ := card_eq_two.mp hd
  have branch (v : α) (hv : v ∈ G.N x) (hz : G.depth v x = 0) : v ∈ s.kernel.V :=
    s.mem_kernel.mpr ⟨G.sub x hv, s.degrees v (G.sub x hv) (s.short.zero_branch (G.flip hv) hz)⟩
  rcases s.toRegularRuns.internal_depths hne hp with ⟨hy,_⟩ | ⟨_,hz⟩
  · have h : y ∈ G.N x := by simp [hp]
    exact ⟨y,branch y h hy,G.flip h⟩
  · have h : z ∈ G.N x := by simp [hp]
    exact ⟨z,branch z h hz,G.flip h⟩

/-- The kernel and its oriented edge labels reconstruct G on its original vertices. -/
theorem SimplePorts.representation (s : G.SimplePorts) :
    ThreeSubdivision G s.kernel s.portVertex := by
  have interior (v u : α) (hu : u ∈ s.kernel.N v) : s.portVertex v u ∉ s.kernel.V := by
    intro h
    have h7 := (s.mem_kernel.mp h).2
    have h2 := (s.portVertex_pair hu).1
    omega
  refine ⟨fun _ hv => (s.mem_kernel.mp hv).1, fun _ _ h => (s.portVertex_spec h).1,
    fun _ _ h => (s.portVertex_spec h).2, fun _ _ h => (s.portVertex_pair h).1,
    interior, fun _ _ h => (s.portVertex_pair h).2, ?_, ?_, ?_⟩
  · intro v u w z hu hz he
    have hw := G.flip (s.portVertex_spec hz).1
    rw [← he, (s.portVertex_pair hu).2, mem_insert, mem_singleton] at hw
    rcases hw with hw | hw
    · subst w
      have h := congrArg (G.endPort v) he
      rw [(s.portVertex_spec hu).2, (s.portVertex_spec hz).2] at h
      exact ⟨rfl,h⟩
    · have hwV := s.kernel.mem_of_adj hz
      rw [hw] at hwV
      exact (interior u v (s.kernel.flip hu) hwV).elim
  · intro x hx
    by_cases hd : G.D x = 2
    · obtain ⟨v,hv,hxv⟩ := s.adjacent_branch hd
      exact Or.inr ⟨v,s.incident_label hv hxv⟩
    · have hm := s.short.many x hx
      exact Or.inl (s.mem_kernel.mpr ⟨hx,s.degrees x hx (by omega)⟩)
  · intro v hv
    ext x
    rw [mem_image]
    constructor
    · exact s.incident_label hv
    · rintro ⟨u,hu,rfl⟩
      exact (s.portVertex_spec hu).1

end WalkExtrema.Graph
