import ClawChoice

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

namespace Graph

variable {V : Type*} {G : Graph V} {A F X Y : Finset V} {v y a : V} {w : V → ℕ}

def touch (G : Graph V) (A Y : Finset V) : Finset V :=
  A.filter fun x ↦ ∃ y ∈ Y, y ∈ G.N x

theorem mem_touch : a ∈ G.touch A Y ↔ a ∈ A ∧ ∃ y ∈ Y, y ∈ G.N a :=
  mem_filter

theorem exchange (ia : G.Independent A) (iy : G.Independent Y) :
    G.Independent ((A \ G.touch A Y) ∪ Y) := by
  intro x hx z hz
  rcases mem_union.mp hx with ax|yx <;> rcases mem_union.mp hz with az|yz
  · exact ia _ (mem_sdiff.mp ax).1 _ (mem_sdiff.mp az).1
  · exact fun e ↦ (mem_sdiff.mp ax).2 (mem_touch.mpr ⟨(mem_sdiff.mp ax).1,z,yz,e⟩)
  · exact fun e ↦ (mem_sdiff.mp az).2 (mem_touch.mpr ⟨(mem_sdiff.mp az).1,x,yx,G.symm x z e⟩)
  exact iy _ yx _ yz

theorem Independent.extend (ind : G.Independent F) (non : ∀ z ∈ F, z ∉ G.N a) :
    G.Independent (insert a F) := by
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|fi <;> rcases mem_insert.mp hj with rfl|fj
  · exact G.loop _
  · exact non _ fj
  · exact fun e ↦ non _ fi (G.symm _ _ e)
  exact ind _ fi _ fj

/-- A better witness using the least possible number of new vertices. -/
structure MinimalChange (G : Graph V) (w : V → ℕ) (A X F : Finset V) : Prop where
  sub : F ⊆ X
  independent : G.Independent F
  improves : Better w A F
  min : ∀ T ⊆ X, G.Independent T → Better w A T → #(F \ A) ≤ #(T \ A)

theorem minimalChange_exists (ex : ∃ F ⊆ X, G.Independent F ∧ Better w A F) :
    ∃ F, MinimalChange G w A X F := by
  let J := X.powerset.filter fun T ↦ G.Independent T ∧ Better w A T
  obtain ⟨F,fx,fi,fb⟩ := ex
  have j : J.Nonempty := ⟨F,mem_filter.mpr ⟨mem_powerset.mpr fx,fi,fb⟩⟩
  obtain ⟨T,t,win⟩ := exists_min_image J (fun Z ↦ #(Z \ A)) j
  obtain ⟨tx,ti,tb⟩ := mem_filter.mp t
  exact ⟨T,mem_powerset.mp tx,ti,tb,fun H hx hi hb ↦
    win H (mem_filter.mpr ⟨mem_powerset.mpr hx,hi,hb⟩)⟩

/-- Removing any one new vertex leaves a set with at least as many
    neighbors in the old independent set as vertices. -/
theorem MinimalChange.hall (f : G.MinimalChange w A X F) (ia : G.Independent A)
    (ax : A ⊆ X) (p : v ∈ F \ A) :
    #((F \ A).erase v) ≤ #(G.touch A ((F \ A).erase v)) := by
  let D := (F \ A).erase v
  let L := G.touch A D
  have da : ∀ x ∈ D, x ∉ A := fun _ h ↦ (mem_sdiff.mp (mem_of_mem_erase h)).2
  have df : D ⊆ F := fun _ h ↦ (mem_sdiff.mp (mem_of_mem_erase h)).1
  have la : L ⊆ A := fun _ h ↦ (mem_touch.mp h).1
  have sep : Disjoint (A \ L) D :=
    disjoint_left.mpr (fun x h k ↦ da x k (mem_sdiff.mp h).1)
  have sub : (A \ L) ∪ D ⊆ X := union_subset (sdiff_subset.trans ax) (df.trans f.sub)
  have cost : #D + 1 = #(F \ A) := card_erase_add_one p
  change #D ≤ #L
  by_contra! h
  have win : Better w A ((A \ L) ∪ D) := by
    left
    rw [card_union_of_disjoint sep]
    have := card_sdiff_add_card_eq_card la
    omega
  have bound := f.min _ sub (exchange ia (f.independent.shrink df)) win
  have rev : ((A \ L) ∪ D) \ A ⊆ D := by
    intro x hx
    obtain ⟨hu,na⟩ := mem_sdiff.mp hx
    exact (mem_union.mp hu).resolve_left (fun h' ↦ na (mem_sdiff.mp h').1)
  have := card_le_card rev
  omega

theorem MinimalChange.swap (f : G.MinimalChange w A X F) (ax : A ⊆ X)
    (p : v ∈ F \ A) (lead : #A = #F → ∀ z ∈ A, z ∉ F → w z < w v)
    (hy : y ∈ (F \ A).erase v) (ha : a ∈ A) (out : a ∉ F) :
    ¬G.Independent (insert a (F.erase y)) := by
  intro ind
  obtain ⟨yv,yy⟩ := mem_erase.mp hy
  obtain ⟨yf,_⟩ := mem_sdiff.mp yy
  obtain ⟨vf,va⟩ := mem_sdiff.mp p
  have card : #(insert a (F.erase y)) = #F := by
    rw [card_insert_of_notMem (fun h ↦ out (mem_of_mem_erase h)),card_erase_add_one yf]
  have win : Better w A (insert a (F.erase y)) := by
    rcases f.improves with e|⟨e,_⟩
    · exact Or.inl (e.trans_eq card.symm)
    refine Or.inr ⟨e.trans card.symm,v,mem_insert_of_mem (mem_erase.mpr ⟨yv.symm,vf⟩),va,?_⟩
    intro z za nz
    apply lead e z za
    intro zf
    have zy : z ≠ y := fun h ↦ (mem_sdiff.mp yy).2 (h ▸ za)
    exact nz (mem_insert_of_mem (mem_erase.mpr ⟨zy,zf⟩))
  have bound := f.min _ (insert_subset (ax ha) ((erase_subset _ _).trans f.sub)) ind win
  have sub : insert a (F.erase y) \ A ⊆ (F \ A).erase y := by
    intro z hz
    obtain ⟨h,za⟩ := mem_sdiff.mp hz
    have he := (mem_insert.mp h).resolve_left (fun e ↦ za (e.symm ▸ ha))
    obtain ⟨zy,zf⟩ := mem_erase.mp he
    exact mem_erase.mpr ⟨zy,mem_sdiff.mpr ⟨zf,za⟩⟩
  exact (card_lt_card (erase_ssubset yy)).not_ge (bound.trans (card_le_card sub))

end Graph

end ClawStars
end
