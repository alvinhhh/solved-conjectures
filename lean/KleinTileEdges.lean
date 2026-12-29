import KleinTileTable

/-! The eight circuit points, their edge sums and the obstruction
from disjoint edges. -/

namespace KleinTile

variable {V I : Type} [AddCommGroup V] [DecidableEq V] [Fintype I]
    {P : Geometry V I}

structure Circuit (P : Geometry V I) where
  C : Finset V
  eight : C.card = 8
  edge : ∀ x, x ≠ 0 → x ∉ P.Z → ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ x = a+b
  meet : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
    a ≠ b → c ≠ d → (a+b)+(c+d) ∉ P.Z → a=c ∨ a=d ∨ b=c ∨ b=d

def Clique (P : Geometry V I) (D : Finset V) : Prop :=
    ∀ v ∈ D, ∀ w ∈ D, v+w ∉ P.Z

variable {D : Finset V} {a b c : V} (K : Circuit P)

def Circuit.star (t : V) := K.C.image (fun x => t+x)

theorem Circuit.star_edge (ha : a ∈ K.C) (hb : b ∈ K.C) (ab : a ≠ b)
    (cl : Clique P D) (z : 0 ∈ D) (e : a+b ∈ D) {x : V}
    (hx : x ∈ D) : x ∈ K.star a ∨ x ∈ K.star b := by
  by_cases n : x = 0
  · exact Or.inl (Finset.mem_image.mpr ⟨a,ha,(P.double a).trans n.symm⟩)
  have miss := cl 0 z x hx
  rw [zero_add] at miss
  obtain ⟨r,hr,s,hs,rs,rfl⟩ := K.edge x n miss
  rcases K.meet _ ha _ hb _ hr _ hs ab rs (cl _ e _ hx) with h|h|h|h
  · exact Or.inl (Finset.mem_image.mpr ⟨s,hs,by rw [h]⟩)
  · exact Or.inl (Finset.mem_image.mpr ⟨r,hr,by rw [h,add_comm]⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨s,hs,by rw [h]⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨r,hr,by rw [h,add_comm]⟩)

theorem Circuit.witness (ha : a ∈ K.C) (hb : b ∈ K.C) (ab : a ≠ b)
    (cl : Clique P D) (z : 0 ∈ D) (e : a+b ∈ D)
    (bad : ¬D ⊆ K.star b) : ∃ t ∈ K.C, a ≠ t ∧ b ≠ t ∧ a+t ∈ D := by
  obtain ⟨x,hx,he⟩ := Finset.not_subset.mp bad
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ((K.star_edge ha hb ab cl z e hx).resolve_right he)
  refine ⟨t,ht,?_,?_,hx⟩
  · rintro rfl
    exact he (Finset.mem_image.mpr ⟨b,hb,(P.double b).trans (P.double a).symm⟩)
  · rintro rfl
    exact he (Finset.mem_image.mpr ⟨a,ha,add_comm _ _⟩)

theorem Circuit.two_options (ha : a ∈ K.C) (hb : b ∈ K.C) (hc : c ∈ K.C)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cl : Clique P D) (e : b+c ∈ D) {x : V} (hx : x ∈ D)
    (sx : x ∈ K.star a) : x=0 ∨ x=a+b ∨ x=a+c := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp sx
  by_cases h : a = t
  · left
    rw [h,P.double]
  rcases K.meet _ ha _ ht _ hb _ hc h bc (cl _ hx _ e) with eq|eq|eq|eq
  · exact (ab eq).elim
  · exact (ac eq).elim
  · exact Or.inr (Or.inl (congrArg (a+·) eq))
  · exact Or.inr (Or.inr (congrArg (a+·) eq))


end KleinTile
