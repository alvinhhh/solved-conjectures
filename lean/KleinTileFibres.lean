import KleinTileColumns
import Mathlib.Data.Finset.Prod

/-! Every spectrum is a full cylinder over an eight-set avoiding
all nonzero singular differences. -/

namespace KleinTile

variable {V I Y : Type} [AddCommGroup V] [DecidableEq V] [Fintype I] [Fintype Y]
    {P : Geometry V I} {A : Stack P Y} {S : Finset (V × Y)}

omit [AddCommGroup V] [Fintype Y] in
theorem occupied {v : V} (hv : v ∈ S.image Prod.fst) : 0 < mass S v := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  exact mass_positive S hp

theorem Orthogonal.whole (h : Orthogonal A S) {v : V}
    (hv : v ∈ S.image Prod.fst) (y : Y) : (v,y) ∈ S := by
  classical
  let fibre := S.filter (fun p => p.1 = v)
  let line := (Finset.univ : Finset Y).image (Prod.mk v)
  have m := h.full_mass v (occupied hv)
  have n : fibre.card = 8 := by
    have e : mass S v = (fibre.card : ℤ) := by simp only [mass,Finset.sum_boole,fibre]
    omega
  have incl : fibre ⊆ line := by
    intro p hp
    obtain ⟨_,eq⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨p.2,Finset.mem_univ _,by rw [← eq]⟩
  have n' : line.card ≤ fibre.card :=
    Finset.card_image_le.trans (by rw [Finset.card_univ,A.eight,n])
  have e := Finset.eq_of_subset_of_card_le incl n'
  have hy : (v,y) ∈ line := Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
  rw [← e] at hy
  exact (Finset.mem_filter.mp hy).1

theorem Orthogonal.avoid (h : Orthogonal A S) {v w : V}
    (hv : v ∈ S.image Prod.fst) (hw : w ∈ S.image Prod.fst) : v+w ∉ P.Z := by
  intro hz
  obtain ⟨y,hy⟩ := A.cover (v+w) hz
  have ev := h.full_mass v (occupied hv)
  have e := uniform_away P S h.size h.row_vanish v (A.layer y)
  have b := Finset.single_le_sum (s := P.Z)
    (f := fun z => if z ∈ P.block (A.layer y) then mass S (v+z) else (0 : ℤ))
    (fun z _ => by split
                   · exact mass_nn S _
                   · exact le_rfl) hz
  have c : v+(v+w) = w := by rw [← add_assoc,P.double,zero_add]
  rw [ite_eq_left hy,c,e,ev] at b
  have p := occupied hw
  omega

theorem Orthogonal.cylinder (h : Orthogonal A S) :
    ∃ D : Finset V, D.card = 8 ∧ S = D ×ˢ (Finset.univ : Finset Y) ∧
      ∀ v ∈ D, ∀ w ∈ D, v+w ∉ P.Z := by
  let D := S.image Prod.fst
  have e : S = D ×ˢ (Finset.univ : Finset Y) := by
    ext p
    rw [Finset.mem_product]
    refine ⟨fun hp => ⟨Finset.mem_image_of_mem _ hp,Finset.mem_univ _⟩,?_⟩
    rintro ⟨hv,_⟩
    exact h.whole hv p.2
  refine ⟨D,?_,e,fun _ hv _ hw => h.avoid hv hw⟩
  have t := h.size
  rw [e,Finset.card_product,Finset.card_univ,A.eight] at t
  omega


end KleinTile
