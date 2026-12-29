import WalkRigidity

/-! Contract each three-edge run to an edge between its two branches. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {v x y u : α}

/-- The branch reached by leaving v through x. -/
def endPort (G : Graph α) (v x : α) : α := G.prev (G.prev x v) x

private lemma two_of_pos_depth (h : 0 < G.depth x y) : G.D x = 2 := by
  by_contra hn
  rw [depth, ite_eq_right hn] at h
  exact lt_irrefl _ h

lemma RegularRuns.port (r : G.RegularRuns) (hd : G.D v = 7) (hx : x ∈ G.N v) :
    ∃ y, y ≠ v ∧ G.endPort v x ≠ x ∧ G.N x = {v,y} ∧ G.N y = {x,G.endPort v x} ∧
      G.D (G.endPort v x) = 7 ∧ G.endPort v x ∈ G.V ∧ y ∈ G.N (G.endPort v x) ∧
      G.endPort (G.endPort v x) y = v := by
  have hl := r.lengths v x hx
  rw [runLength, depth_branch (show 3 ≤ G.D v by omega)] at hl
  let y := G.prev x v
  obtain ⟨hy,hNx⟩ : y ≠ v ∧ G.N x = {v,y} :=
    prev_spec (G.flip hx) (two_of_pos_depth (show 0 < G.depth x v by omega))
  have hstep := r.short.depth_step hy.symm hNx
  have hxy : x ∈ G.N y := G.flip (by simp [hNx])
  obtain ⟨hne,hNy⟩ : G.endPort v x ≠ x ∧ G.N y = {x,G.endPort v x} :=
    prev_spec hxy (two_of_pos_depth (show 0 < G.depth y x by omega))
  have hlast := r.short.depth_step hne.symm hNy
  have hu : y ∈ G.N (G.endPort v x) := G.flip (by simp [hNy])
  have hb := r.short.zero_branch hu (by omega)
  have hV := G.mem_of_adj hu
  refine ⟨y,hy,hne,hNx,hNy,r.degrees _ hV hb,hV,hu,?_⟩
  change G.prev (G.prev y (G.endPort v x)) y = v
  rw [prev_eq hne (show G.N y = {G.endPort v x,x} by rw [hNy,pair_comm])]
  exact prev_eq hy (by rw [hNx,pair_comm])

/-- No run returns to its starting branch, and different ports there
lead to different branches. -/
structure SimplePorts (G : Graph α) : Prop extends G.RegularRuns where
  distinct : ∀ v, G.D v = 7 → ∀ x ∈ G.N v, G.endPort v x ≠ v
  unique : ∀ v, G.D v = 7 → Set.InjOn (G.endPort v) ↑(G.N v)

private def portNeighbors (G : Graph α) (v : α) : Finset α :=
  if G.D v = 7 then (G.N v).image (G.endPort v) else ∅

private lemma mem_portNeighbors :
    u ∈ G.portNeighbors v ↔ G.D v = 7 ∧ ∃ x ∈ G.N v, G.endPort v x = u := by
  by_cases hd : G.D v = 7 <;> simp [portNeighbors,hd]

def SimplePorts.kernel (s : G.SimplePorts) : Graph α where
  V := G.V.filter (fun v => G.D v = 7)
  N := G.portNeighbors
  sub := by
    intro v u hu
    obtain ⟨hd,x,hx,rfl⟩ := mem_portNeighbors.mp hu
    obtain ⟨_,_,_,_,_,hd',hV,_⟩ := s.toRegularRuns.port hd hx
    exact mem_filter.mpr ⟨hV,hd'⟩
  flip := by
    intro v u hu
    obtain ⟨hd,x,hx,rfl⟩ := mem_portNeighbors.mp hu
    obtain ⟨y,_,_,_,_,hd',_,hy,he⟩ := s.toRegularRuns.port hd hx
    exact mem_portNeighbors.mpr ⟨hd',y,hy,he⟩
  loop := by
    intro v hv
    obtain ⟨hd,x,hx,he⟩ := mem_portNeighbors.mp hv
    exact s.distinct v hd x hx he

lemma SimplePorts.mem_kernel (s : G.SimplePorts) :
    v ∈ s.kernel.V ↔ v ∈ G.V ∧ G.D v = 7 := mem_filter

lemma SimplePorts.kernel_N (s : G.SimplePorts) (hd : G.D v = 7) :
    s.kernel.N v = (G.N v).image (G.endPort v) := by
  change G.portNeighbors v = _
  rw [portNeighbors, ite_eq_left hd]

lemma SimplePorts.kernel_degree (s : G.SimplePorts) (v : α) (hv : v ∈ s.kernel.V) :
    s.kernel.D v = 7 := by
  have hd := (s.mem_kernel.mp hv).2
  rw [D, s.kernel_N hd, card_image_of_injOn (s.unique v hd)]
  exact hd

/-- Extend a cut of branches by one edge on each incident run.
An edge leaving this set crosses the middle of a run. -/
lemma SimplePorts.kernel_connected (s : G.SimplePorts) (hc : G.Connected) :
    s.kernel.Connected := by
  intro y hy S hS hne hout
  obtain ⟨hyV,hdy⟩ := s.mem_kernel.mp hy
  have hd : ∀ v ∈ S, G.D v = 7 := fun _ hv => (s.mem_kernel.mp (hS hv)).2
  let T := S ∪ S.biUnion G.N
  have hT : T ⊆ G.V := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact (s.mem_kernel.mp (hS h)).1
    obtain ⟨v,_,hzv⟩ := mem_biUnion.mp h
    exact G.sub v hzv
  have hyT : y ∉ T := by
    intro h
    rcases mem_union.mp h with h' | h'
    · exact hout h'
    obtain ⟨v,hv,hyv⟩ := mem_biUnion.mp h'
    obtain ⟨z,hz,_,hp,_⟩ := s.toRegularRuns.port (hd v hv) hyv
    have h2 := degree_pair hz.symm hp
    omega
  obtain ⟨a,ha⟩ := hne
  obtain ⟨x,hx,w,hw,hwT⟩ := hc y hyV T hT ⟨a,mem_union.mpr (Or.inl ha)⟩ hyT
  rcases mem_union.mp hx with hxS | hxN
  · exact (hwT (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x,hxS,hw⟩)))).elim
  obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp hxN
  obtain ⟨z,_,_,hp,_,_,_,hz,_⟩ := s.toRegularRuns.port (hd v hv) hxv
  rw [hp,mem_insert,mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact (hwT (mem_union.mpr (Or.inl hv))).elim
  refine ⟨v,hv,G.endPort v x,?_,?_⟩
  · rw [s.kernel_N (hd v hv)]
    exact mem_image.mpr ⟨x,hxv,rfl⟩
  · intro hu
    exact hwT (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨_,hu,hz⟩)))

end WalkExtrema.Graph
