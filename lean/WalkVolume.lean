import WalkBoundary

/-! Connectivity, order and size under three-edge subdivision. -/
noncomputable section
namespace WalkExtrema.Graph.ThreeSubdivision
open Finset
variable {α : Type*} [DecidableEq α] {G F : Graph α} {p : α → α → α}

theorem connected (σ : G.ThreeSubdivision F p) (hf : F.Connected) : G.Connected := by
  intro y hy S hs hne hout
  by_contra hn
  have closed : ∀ x ∈ S, ∀ u ∈ G.N x, u ∈ S :=
    fun x hx u hu => by_contra fun he => hn ⟨x,hx,u,hu,he⟩
  have lift : ∀ x ∈ S, ∀ z ∈ F.N x, z ∈ S := by
    intro x hx z hz
    have ha := closed _ hx _ (σ.incident x z hz)
    have hb := closed _ ha (p z x) (by simp [σ.neighbors x z hz])
    exact closed _ hb z (G.flip (σ.incident z x (F.flip hz)))
  have hin : (S ∩ F.V).Nonempty := by
    obtain ⟨w,hw⟩ := hne
    rcases σ.cover w (hs hw) with hw' | ⟨x,z,hz,rfl⟩
    · exact ⟨w,mem_inter.mpr ⟨hw,hw'⟩⟩
    · exact ⟨x,mem_inter.mpr ⟨closed _ hw _ (G.flip (σ.incident x z hz)),F.mem_of_adj hz⟩⟩
  have hall : F.V ⊆ S := by
    intro v hv
    by_contra h
    obtain ⟨x,hx,z,hz,hout'⟩ := hf v hv (S ∩ F.V) inter_subset_right hin
      (fun e => h (mem_inter.mp e).1)
    exact hout' (mem_inter.mpr ⟨lift _ (mem_inter.mp hx).1 _ hz,F.sub x hz⟩)
  apply hout
  rcases σ.cover y hy with hy' | ⟨x,z,hz,rfl⟩
  · exact hall hy'
  · exact closed _ (hall (F.mem_of_adj hz)) _ (σ.incident x z hz)

theorem interior_count (σ : G.ThreeSubdivision F p) :
    (G.V \ F.V).card = F.mass F.V := by
  let S : α → Finset α := fun x => (F.N x).image (p x)
  have hdis : (F.V : Set α).PairwiseDisjoint S := by
    intro x _ z _ hne
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw,he⟩ := mem_image.mp hv'
    exact hne (σ.injective x u z w hu hw he.symm).1
  have he : G.V \ F.V = F.V.biUnion S := by
    ext u
    rw [mem_sdiff,mem_biUnion]
    constructor
    · rintro ⟨hu,hu'⟩
      obtain ⟨v,z,hz,rfl⟩ := (σ.cover u hu).resolve_left hu'
      exact ⟨v,F.mem_of_adj hz,mem_image.mpr ⟨z,hz,rfl⟩⟩
    · rintro ⟨v,hv,h⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact ⟨G.sub v (σ.incident v z hz),σ.interior v z hz⟩
  rw [he,card_biUnion hdis,F.mass_all]
  exact sum_congr rfl fun x _ => card_image_of_injOn fun z hz w hw e =>
    (σ.injective x z x w hz hw e).2

theorem order (σ : G.ThreeSubdivision F p) :
    G.V.card = F.V.card + F.mass F.V := by
  rw [← σ.interior_count,add_comm,card_sdiff_add_card_eq_card σ.branches]

theorem volume (σ : G.ThreeSubdivision F p) :
    G.mass G.V = 3*F.mass F.V := by
  have hi : ∑ v ∈ G.V \ F.V, G.D v = 2 * F.mass F.V := by
    rw [← σ.interior_count]
    calc
      _ = ∑ _ ∈ G.V \ F.V, 2 := by
        apply sum_congr rfl
        intro v hv
        obtain ⟨hvG,hvF⟩ := mem_sdiff.mp hv
        obtain ⟨x,z,hz,rfl⟩ := (σ.cover v hvG).resolve_left hvF
        exact σ.degree x z hz
      _ = _ := by simp [mul_comm]
  have hb : ∑ v ∈ F.V, G.D v = F.mass F.V := by
    rw [F.mass_all]
    exact sum_congr rfl fun _ hv => σ.branch_degree hv
  rw [G.mass_all,← sum_sdiff σ.branches,hi,hb]
  omega

end WalkExtrema.Graph.ThreeSubdivision
