import SharpGap
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! In a cyclic group two different supergroups of a fixed subgroup
cannot both have relative index two. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G] [IsAddCyclic G]
variable {A : Set G} {r s : Series G}

theorem spacing_three (G : Type) [AddCommGroup G] [Finite G] [IsAddCyclic G] :
    Spacing G 3 := by
  intro H K T hk ht hi
  have hc := index_strict ht
  have hd := index_strict hk
  have ne : H.relIndex K ≠ H.relIndex T := by
    intro eq
    have h₁ := AddSubgroup.relIndex_mul_card H K
    have h₂ := AddSubgroup.relIndex_mul_card H T
    rw [inf_of_le_left hk.le,eq] at h₁
    rw [inf_of_le_left ht.le] at h₂
    have e : K = T := IsAddCyclic.addSubgroup_eq_iff_card_eq.mpr (h₁.symm.trans h₂)
    rw [e,inf_idem] at hi
    exact ht.ne hi.symm
  by_cases h : 3 ≤ H.relIndex T
  · exact le_trans (show 3 ≤ H.relIndex T ^ 1 by simpa only [pow_one] using h)
      (Nat.pow_le_pow_right (by omega) (by omega))
  have e : H.relIndex T = 2 := by omega
  exact le_trans (show 3 ≤ H.relIndex T ^ 2 by rw [e]; decide)
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem third_bound (ha : A.Nonempty)
    (h : Allowed A s) (he : bound A s = count ⊥ A) (v : Allowed A r) (ne : r ≠ s) :
    3 * bound A r ≤ count ⊥ A :=
  series_gap (spacing_three G) ha h he v ne


end SharpSeries
