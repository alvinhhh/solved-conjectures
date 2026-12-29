import WalkConstruct
import WalkBridge

/-! Injective relabeling preserves connectivity, directed mean hitting times
and the order and edge count. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {F : Graph α}
  {G : Graph β} {φ : α → β} {A : ℝ}

structure Relabel (F : Graph α) (G : Graph β) (φ : α → β) : Prop where
  inj : Function.Injective φ
  verts : G.V = F.V.image φ
  nbr : ∀ x ∈ F.V, G.N (φ x) = (F.N x).image φ

namespace Relabel

omit [DecidableEq α] in
lemma mem (e : Relabel F G φ) {x : α} (hx : x ∈ F.V) : φ x ∈ G.V := by
  rw [e.verts]
  exact mem_image_of_mem _ hx

omit [DecidableEq α] in
lemma obtain_v (e : Relabel F G φ) {w : β} (hw : w ∈ G.V) :
    ∃ x ∈ F.V, φ x = w := by
  rw [e.verts] at hw
  exact mem_image.mp hw

omit [DecidableEq α] in
lemma order (e : Relabel F G φ) : G.V.card = F.V.card := by
  rw [e.verts, card_image_of_injective _ e.inj]

lemma volume (e : Relabel F G φ) : G.mass G.V = F.mass F.V := by
  rw [G.mass_all, F.mass_all, e.verts, sum_image e.inj.injOn]
  apply sum_congr rfl
  intro x hx
  rw [D, e.nbr x hx, card_image_of_injective _ e.inj, D]

omit [DecidableEq α] in
theorem connected (e : Relabel F G φ) (hf : F.Connected) : G.Connected := by
  intro w hw S hs hn hwS
  obtain ⟨y,hy,rfl⟩ := e.obtain_v hw
  obtain ⟨z,hz⟩ := hn
  obtain ⟨a,ha,rfl⟩ := e.obtain_v (hs hz)
  let T := F.V.filter (fun v => φ v ∈ S)
  have ht : T.Nonempty := ⟨a, mem_filter.mpr ⟨ha,hz⟩⟩
  obtain ⟨u,hu,v,hv,hvT⟩ := hf y hy T (filter_subset _ _) ht
    (fun h => hwS (mem_filter.mp h).2)
  obtain ⟨huF,huS⟩ := mem_filter.mp hu
  refine ⟨φ u,huS,φ v,?_,fun h => hvT (mem_filter.mpr ⟨F.sub u hv,h⟩)⟩
  rw [e.nbr u huF]
  exact mem_image_of_mem _ hv

theorem means (e : Relabel F G φ) (hf : F.Connected)
    {x y : α} (hx : x ∈ F.V) (hy : y ∈ F.V) :
    G.mean (φ x) (φ y) = F.mean x y := by
  have h := mean_hits (e.connected hf) _ (e.mem hy)
  have h' : F.Solution y (fun v => G.mean (φ v) (φ y)) := by
    refine ⟨h.1,?_⟩
    intro z hz hzy
    have k := h.2 _ (e.mem hz) (e.inj.ne hzy)
    rw [drift, e.nbr z hz, sum_image e.inj.injOn] at k
    exact k
  exact solution_unique hy (hf _ hy) h' (mean_hits hf _ hy) x hx

theorem within (e : Relabel F G φ) (hf : F.Connected)
    (h : F.Within F.mean A) : G.Within G.mean A := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := e.obtain_v hu
  obtain ⟨y,hy,rfl⟩ := e.obtain_v hv
  rw [e.means hf hx hy]
  exact h x hx y hy

theorem commutes (e : Relabel F G φ) (hf : F.Connected)
    (h : F.Commutes A) : G.Commutes A := by
  intro u v hv
  obtain ⟨x,hx,rfl⟩ := e.obtain_v (G.mem_of_adj hv)
  rw [e.nbr x hx] at hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  rw [e.means hf hx (F.sub x hy), e.means hf (F.sub x hy) hx]
  exact h x y hy

theorem peak (e : Relabel F G φ) (hf : F.Connected)
    (h : F.Peak A) : G.Peak A := by
  obtain ⟨hu,x,hx,y,hy,he⟩ := h
  exact ⟨e.within hf hu,φ x,e.mem hx,φ y,e.mem hy,(e.means hf hx hy).trans he⟩

end Relabel

theorem relabel_copy (F : Graph α) : Relabel F F.copyGraph Sum.inl :=
  ⟨Sum.inl_injective, rfl, fun _ _ => rfl⟩

end WalkExtrema.Graph
