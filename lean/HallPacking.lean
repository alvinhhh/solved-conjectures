import HallCodes
import Mathlib.Data.Fintype.Prod

/-! Counting by ordered representations. A packing of the right size
is a partition. Each complementary-coordinate fiber is itself a tiling
after killing that coordinate in the list of steps. -/

namespace HallShift

variable {I G : Type} [AddCommGroup G] {a : I → G} {C : Set G}

def place (a : I → G) (C : Set G) (z : I × C) := z.2.val - a z.1

theorem Code.no_overlap (h : Code a C) {i j : I} {x y : G}
    (hx : x ∈ C) (hy : y ∈ C) (e : a i - a j = x - y) : i = j := by
  have eq : x - a i = y - a j := sub_eq_sub_iff_sub_eq_sub.mpr e.symm
  apply (h (x - a i)).unique
  · rwa [sub_add_cancel]
  · rwa [eq,sub_add_cancel]

theorem packing (h : ∀ i j, ∀ x ∈ C, ∀ y ∈ C, a i - a j = x - y → i = j) :
    Function.Injective (place a C) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hxy
  change x.val - a i = y.val - a j at hxy
  have : i = j := h i j x x.property y y.property (sub_eq_sub_iff_sub_eq_sub.mp hxy).symm
  subst j
  have ho : x = y := Subtype.ext (sub_left_injective hxy)
  rw [ho]

theorem code_bijective : Code a C ↔ Function.Bijective (place a C) := by
  constructor
  · intro h
    refine ⟨packing (fun _ _ _ hx _ hy => h.no_overlap hx hy),?_⟩
    intro x
    obtain ⟨i,hi,_⟩ := h x
    exact ⟨(i,⟨x + a i,hi⟩),add_sub_cancel_right _ _⟩
  · intro h x
    obtain ⟨⟨i,c⟩,he⟩ := h.surjective x
    change c.val - a i = x at he
    refine ⟨i,?_,?_⟩
    · change x + a i ∈ C
      rw [← he,sub_add_cancel]
      exact c.property
    · intro j hj
      have eq : place a C (j,⟨x + a j,hj⟩) = place a C (i,c) :=
        (add_sub_cancel_right x (a j)).trans he.symm
      exact congrArg Prod.fst (h.injective eq)

theorem Code.size [Fintype I] [Fintype G] [Fintype C] (h : Code a C) :
    Fintype.card I * Fintype.card C = Fintype.card G := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (Equiv.ofBijective _ (code_bijective.mp h))

theorem fill [Fintype I] [Fintype G] [Fintype C]
    (size : Fintype.card I * Fintype.card C = Fintype.card G)
    (h : ∀ i j, ∀ x ∈ C, ∀ y ∈ C, a i - a j = x - y → i = j) : Code a C := by
  apply code_bijective.mpr
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨packing h,by rwa [Fintype.card_prod]⟩

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    {A : I → P × Q} {B : Set (P × Q)}

def fiber (B : Set (P × Q)) (y : Q) : Set P := {x | (x,y) ∈ B}

theorem Code.fiber_code [Fintype I] [Fintype Q] (h : Code A B)
    (cop : (Fintype.card Q).Coprime (Fintype.card I)) (y : Q) :
    Code (fun i => Fintype.card Q • (A i).1) (fiber B y) := by
  intro x
  have b := h.multiplier _ Fintype.card_pos cop (x,y)
  have e (i : I) : Fintype.card Q • A i = (Fintype.card Q • (A i).1, (0 : Q)) := by
    apply Prod.ext
    · rfl
    · change Fintype.card Q • (A i).2 = 0
      exact card_nsmul_eq_zero
  change ∃! i, (x + Fintype.card Q • (A i).1,y) ∈ B
  simpa only [e,Prod.mk_add_mk,add_zero] using b

end HallShift
