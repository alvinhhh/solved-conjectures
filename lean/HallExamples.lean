import HallCodes
import Mathlib.Data.ZMod.Basic

/-! Two connected graphs showing the obstruction to a one-coordinate test. -/

namespace HallShift.Example

abbrev P := ZMod 3 × ZMod 3
abbrev G := P × ZMod 2

def openSteps : Set G := {z | z.2 = 1}
def closedSteps : Set G := {z | z.1 ≠ 0 ∧ z.2 = 1}

def Directions (S : Set G) : Prop :=
  0 ∉ S ∧ (∀ x ∈ S, -x ∈ S) ∧ AddSubgroup.closure S = ⊤

theorem generated {S : Set G} (h : ∀ x : P, x ≠ 0 → (x,1) ∈ S) :
    AddSubgroup.closure S = ⊤ := by
  let H := AddSubgroup.closure S
  have hv : ((0,1) : G) ∈ H := by
    let z : G := ((1,0),1)
    have hz : z ∈ H := AddSubgroup.subset_closure (h _ (by decide))
    rw [show ((0,1) : G) = (z + z) + z from by decide]
    exact H.add_mem (H.add_mem hz hz) hz
  have top (x : P) : (x,1) ∈ H := by
    by_cases he : x = 0
    · rwa [he]
    · exact AddSubgroup.subset_closure (h x he)
  apply top_unique
  rintro ⟨x,y⟩ _
  rcases (show ∀ y : ZMod 2, y = 0 ∨ y = 1 by decide) y with rfl | rfl
  · have e : ((x,0) : G) = (x,1) - (0,1) := by simp
    rw [e]
    exact H.sub_mem (top x) hv
  · exact top x

theorem simple_connected : Directions openSteps ∧ Directions closedSteps := by
  have e : -(1 : ZMod 2) = 1 := by decide
  constructor
  · refine ⟨show (0 : ZMod 2) ≠ 1 by decide,fun x hx => ?_,generated (fun _ _ => rfl)⟩
    change x.2 = 1 at hx
    change -x.2 = 1
    rwa [hx]
  · refine ⟨fun h => h.1 rfl,fun x hx => ?_,generated (fun _ h => ⟨h,rfl⟩)⟩
    change x.1 ≠ 0 ∧ x.2 = 1 at hx
    change -x.1 ≠ 0 ∧ -x.2 = 1
    exact ⟨neg_ne_zero.mpr hx.1,by rwa [hx.2]⟩

theorem open_map : Function.Bijective (fun s : openSteps => s.1.1) := by
  constructor
  · rintro ⟨x,h⟩ ⟨y,g⟩ e
    exact Subtype.ext (Prod.ext e ((show x.2 = 1 from h).trans
      (show y.2 = 1 from g).symm))
  · exact fun x => ⟨⟨(x,1),rfl⟩,rfl⟩

theorem closed_map : Function.Bijective
    (fun s : (insert 0 closedSteps : Set G) => s.1.1) := by
  constructor
  · rintro ⟨x,h⟩ ⟨y,g⟩ e
    change x.1 = y.1 at e
    rcases h with rfl | h <;> rcases g with rfl | g
    · rfl
    · exact (g.1 e.symm).elim
    · exact (h.1 e).elim
    · exact Subtype.ext (Prod.ext e (h.2.trans g.2.symm))
  · intro x
    by_cases h : x = 0
    · exact ⟨⟨0,Or.inl rfl⟩,h.symm⟩
    · exact ⟨⟨(x,1),Or.inr ⟨h,rfl⟩⟩,rfl⟩

theorem witness :
    TotalPerfect openSteps column ∧ Perfect closedSteps column := by
  rw [total_iff,closed_iff,total_iff]
  exact ⟨column_code open_map,column_code closed_map⟩

open scoped Classical

theorem sizes : Fintype.card G = 3^2 * 2 ∧ Fintype.card openSteps = 3^2 ∧
    Fintype.card (insert 0 closedSteps : Set G) = 3^2 := by
  rw [Fintype.card_congr (Equiv.ofBijective _ open_map),
    Fintype.card_congr (Equiv.ofBijective _ closed_map)]
  simp only [G,P,Fintype.card_prod,ZMod.card]
  decide

theorem no_single_coordinate (A : Set G) (h : Fintype.card A = 3^2) :
    (∀ f : A → ZMod 3, ¬ Function.Injective f) ∧
    (∀ f : A → ZMod 2, ¬ Function.Injective f) := by
  constructor <;> intro f inj <;>
    have bad := Fintype.card_le_of_injective f inj <;>
    rw [h,ZMod.card] at bad <;> exact (by decide : ¬ 9 ≤ _) bad

theorem no_cyclic_quotient (f : G →+ ZMod 9) : ¬ Function.Surjective f := by
  rintro onto
  obtain ⟨x,hx⟩ := onto 1
  have six : ∀ y : G, (6 : ℕ) • y = 0 := by decide +kernel
  have eq := congrArg f (six x)
  rw [map_nsmul,map_zero,hx] at eq
  exact (by decide : (6 : ℕ) • (1 : ZMod 9) ≠ 0) eq

end HallShift.Example
