import HallShift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.OrderOfElement

/-! When the number of directions is a Hall divisor of the host order,
projection along the complementary factor tests for a code. -/

namespace HallShift

variable {I P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    {a : I → P × Q} {C : Set (P × Q)}

def column : Set (P × Q) := {x | x.1 = 0}

theorem column_code (h : Function.Bijective (fun i => (a i).1)) :
    Code a column := by
  intro x
  obtain ⟨i,hi⟩ := h.surjective (-x.1)
  change (a i).1 = -x.1 at hi
  refine ⟨i,?_,?_⟩
  · change x.1 + (a i).1 = 0
    rw [hi,add_neg_cancel]
  · intro j hj
    change x.1 + (a j).1 = 0 at hj
    apply h.injective
    change (a j).1 = (a i).1
    rw [hi]
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

variable [Fintype I] [Fintype P] [Fintype Q]

theorem erase_second (h : Code a C) (size : Fintype.card I = Fintype.card P)
    (cop : (Fintype.card P).Coprime (Fintype.card Q)) :
    Code (fun i => (Fintype.card Q • (a i).1, (0 : Q))) C := by
  have hc : (Fintype.card Q).Coprime (Fintype.card I) := size.symm ▸ cop.symm
  have g := h.multiplier (Fintype.card Q) Fintype.card_pos hc
  have e (i : I) : Fintype.card Q • a i = (Fintype.card Q • (a i).1, (0 : Q)) := by
    apply Prod.ext
    · rfl
    · change Fintype.card Q • (a i).2 = 0
      exact card_nsmul_eq_zero
  simpa only [e] using g

theorem projection (size : Fintype.card I = Fintype.card P)
    (cop : (Fintype.card P).Coprime (Fintype.card Q)) :
    (∃ C, Code a C) ↔ Function.Bijective (fun i => (a i).1) := by
  constructor
  · rintro ⟨C,h⟩
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,size⟩
    intro i j e
    apply (erase_second h size cop).injective
    change (a i).1 = (a j).1 at e
    exact congrArg (fun x : P => (Fintype.card Q • x,(0 : Q))) e
  · exact fun h => ⟨column, column_code h⟩

theorem transversal (h : Code a C) (size : Fintype.card I = Fintype.card P)
    (cop : (Fintype.card P).Coprime (Fintype.card Q)) (y : Q) :
    ∃! x : P, (x,y) ∈ C := by
  let b : I → P := fun i => Fintype.card Q • (a i).1
  have g : Code (fun i => (b i,(0 : Q))) C := erase_second h size cop
  have hb : Function.Bijective b := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,size⟩
    intro i j e
    apply g.injective
    exact congrArg (fun x : P => (x,(0 : Q))) e
  have e : ∃! i, (b i,y) ∈ C := by
    simpa only [Prod.mk_add_mk,zero_add,add_zero] using g (0,y)
  obtain ⟨i,hi,hu⟩ := e
  refine ⟨b i,hi,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := hb.surjective x
  exact congrArg b (hu j hx)

end HallShift
