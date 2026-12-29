import HallExamples
import HallCyclic
import HallCirculant

/-! The joint reduction criterion, together with failure of the single
coordinate criterion for both open and closed neighborhoods. -/

namespace HallShift

open scoped Classical

variable {G P Q : Type} [AddCommGroup G] [AddCommGroup P] [AddCommGroup Q]
    (e : G ≃+ P × Q) (A : Set G)

theorem transport_steps (C : Set G) :
    TotalPerfect A C ↔ Code (fun a : A => e a.val) (e.toEquiv.setCongr C) := by
  rw [total_iff]
  unfold Code
  apply e.toEquiv.forall_congr
  intro x
  apply (Equiv.refl A).existsUnique_congr
  intro a
  change x + a.val ∈ C ↔ e x + e a.val ∈ e.toEquiv.setCongr C
  rw [← map_add,map_mem]

variable [Fintype G] [Fintype P] [Fintype Q]
    (cop : (Fintype.card P).Coprime (Fintype.card Q))

include cop

theorem open_joint (size : Fintype.card A = Fintype.card P) :
    (∃ C, TotalPerfect A C) ↔ Function.Bijective (fun a : A => (e a.val).1) := by
  rw [← projection (a := fun a : A => e a.val) size cop]
  exact e.toEquiv.setCongr.exists_congr (transport_steps e A)

theorem closed_joint (size : Fintype.card (insert 0 A : Set G) = Fintype.card P) :
    (∃ C, Perfect A C) ↔
      Function.Bijective (fun a : (insert 0 A : Set G) => (e a.val).1) := by
  simp only [closed_iff]
  apply open_joint e _ cop
  simpa only [← Nat.card_eq_fintype_card] using size

end HallShift

namespace HallShift.Example

open scoped Classical

def Fails (A : Set G) : Prop :=
  Fintype.card A = 3^2 ∧
  (∀ f : A → ZMod 3, ¬ Function.Injective f) ∧
  (∀ f : A → ZMod 2, ¬ Function.Injective f) ∧
  (∀ f : G →+ ZMod 9, ¬ Function.Injective (fun x : A => f x.val))

theorem fails (A : Set G) (h : Fintype.card A = 3^2) : Fails A := by
  obtain ⟨h1,h2⟩ := no_single_coordinate A h
  refine ⟨h,h1,h2,?_⟩
  intro f inj
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by rw [h,ZMod.card]; decide⟩
  apply no_cyclic_quotient f
  intro x
  obtain ⟨a,ha⟩ := bij.surjective x
  exact ⟨a.val,ha⟩

theorem counterexamples :
    Fintype.card G = 3^2 * 2 ∧ ¬ 3^3 ∣ Fintype.card G ∧
    (Directions openSteps ∧ TotalPerfect openSteps column ∧ Fails openSteps) ∧
    (Directions closedSteps ∧ Perfect closedSteps column ∧ Fails (insert 0 closedSteps)) :=
  ⟨sizes.1,by rw [sizes.1]; decide,
    ⟨simple_connected.1,witness.1,fails _ sizes.2.1⟩,
    simple_connected.2,witness.2,fails _
      (by simpa only [← Nat.card_eq_fintype_card] using sizes.2.2)⟩

end HallShift.Example
