import HallCodes
import HallTranslations
import Mathlib.Logic.Equiv.Set

/-! Transport a Cayley neighborhood to coordinates where the directions
are indexed by the first factor. -/

namespace HallShift

variable {P Q G : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup G]
    (e : G ≃+ P × Q) (f : P → Q) (A : Set G)

theorem map_mem (C : Set G) (x : G) :
    e x ∈ e.toEquiv.setCongr C ↔ x ∈ C :=
  by
    constructor
    · rintro ⟨y,hy,eq⟩
      exact e.injective eq ▸ hy
    · exact fun h => ⟨x,h,rfl⟩

theorem mapped_origin (C : Set G) : 0 ∈ e.toEquiv.setCongr C ↔ 0 ∈ C := by
  simpa only [map_zero] using map_mem e C 0

def stepEquiv (ha : ∀ x, x ∈ A ↔ (e x).2 = f (e x).1) : A ≃ P where
  toFun a := (e a.val).1
  invFun x := ⟨e.symm (steps f x),(ha _).mpr (by rw [e.apply_symm_apply]; rfl)⟩
  left_inv a := by
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext rfl ((ha _).mp a.property).symm
  right_inv x := congrArg Prod.fst (e.apply_symm_apply (steps f x))

variable (ha : ∀ x, x ∈ A ↔ (e x).2 = f (e x).1)
include ha

theorem step_image (a : A) :
    steps f (stepEquiv e f A ha a) = e a.val :=
  Prod.ext rfl ((ha _).mp a.property).symm

theorem transport (C : Set G) :
    TotalPerfect A C ↔ Code (steps f) (e.toEquiv.setCongr C) := by
  rw [total_iff]
  unfold Code
  apply e.toEquiv.forall_congr
  intro x
  apply (stepEquiv e f A ha).existsUnique_congr
  intro a
  change x + a.val ∈ C ↔ e x + steps f (stepEquiv e f A ha a) ∈ e.toEquiv.setCongr C
  rw [step_image e f A ha,← map_add,map_mem]

end HallShift
