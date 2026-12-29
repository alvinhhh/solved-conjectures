import HallProjection
import Mathlib.Data.Fintype.Sets

/-! The open and closed neighborhood tests in a product of coprime orders. -/

namespace HallShift

open scoped Classical

variable {G : Type} [AddCommGroup G]

def TotalPerfect (S C : Set G) : Prop :=
  ∀ x : G, ∃! y, y ∈ C ∧ y - x ∈ S

def Perfect (S C : Set G) : Prop :=
  ∀ x : G, ∃! y, y ∈ C ∧ (y = x ∨ y - x ∈ S)

theorem total_iff (S C : Set G) :
    TotalPerfect S C ↔ Code (fun s : S => s.1) C := by
  constructor
  · intro h x
    obtain ⟨y,⟨hy,hs⟩,hu⟩ := h x
    refine ⟨⟨y-x,hs⟩,?_,?_⟩
    · change x + (y-x) ∈ C
      rwa [add_sub_cancel]
    · intro i hi
      have e := hu (x + i.1) ⟨hi, by simp⟩
      apply Subtype.ext
      change i.1 = y - x
      rw [← e,add_sub_cancel_left]
  · intro h x
    obtain ⟨s,hs,hu⟩ := h x
    refine ⟨x+s.1,⟨hs,by simp⟩,?_⟩
    rintro y ⟨hy,hd⟩
    have e : (⟨y-x,hd⟩ : S) = s := hu ⟨y-x,hd⟩ (by
      change x + (y-x) ∈ C
      rwa [add_sub_cancel])
    rw [← e]
    exact (add_sub_cancel x y).symm

theorem closed_iff (S C : Set G) :
    Perfect S C ↔ TotalPerfect (insert 0 S) C := by
  simp only [Perfect,TotalPerfect,Set.mem_insert_iff,sub_eq_zero]

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Fintype P] [Fintype Q]
    (S : Set (P × Q)) (cop : (Fintype.card P).Coprime (Fintype.card Q))

include cop

theorem total_projection (size : Fintype.card S = Fintype.card P) :
    (∃ C, TotalPerfect S C) ↔ Function.Bijective (fun s : S => s.1.1) := by
  simp only [total_iff]
  exact projection size cop

theorem perfect_projection (size : Fintype.card (insert 0 S : Set (P × Q)) = Fintype.card P) :
    (∃ C, Perfect S C) ↔ Function.Bijective (fun s : (insert 0 S : Set (P × Q)) => s.1.1) := by
  simp only [closed_iff,total_iff]
  exact projection size cop

theorem all_total (size : Fintype.card S = Fintype.card P)
    {C : Set (P × Q)} (h : TotalPerfect S C) (y : Q) :
    ∃! x, (x,y) ∈ C :=
  transversal ((total_iff _ _).mp h) size cop y

theorem all_perfect (size : Fintype.card (insert 0 S : Set (P × Q)) = Fintype.card P)
    {C : Set (P × Q)} (h : Perfect S C) (y : Q) :
    ∃! x, (x,y) ∈ C :=
  transversal ((total_iff _ _).mp ((closed_iff _ _).mp h)) size cop y

end HallShift
