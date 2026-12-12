import KnappCombine
import KnappGroup
import KnappPositive
import KnappFirst

/-! A nonhereditary interval greedoid cannot satisfy the coefficient identities. -/
open Finset
open scoped Classical
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]

namespace Critical
variable {G : IntervalGreedoid α} {E S N : Finset α}
  {b : Finset α → Finset α} {k : ℕ} (h : Critical G E S N b k)
include h

lemma flat_gap {F : Finset α} (hs : F ⊆ S) (hr : rank G F = k) (hk : 0 < k) :
    0 < (∑ I ∈ F.powerset, if G.feasible I ∧ I.card = k then (1 : ℤ) else 0) -
        alt G k F := by
  apply sub_pos.mpr
  apply basis_gap F G.feasible k G.empty
  · exact fun X hx hf Y hy => h.hered X hf (hx.trans hs) Y hy
  · exact fun X hx hf => (card_le_rank G hf hx).trans hr.le
  · exact fun X Y _ _ hf hg ht => G.augment X Y hf hg ht
  · obtain ⟨B,hB⟩ := exists_basis G F
    exact ⟨B,hB.2.1,hB.1,(IsBasis.card_eq_rank G hB).trans hr⟩
  · exact hk

theorem defect_positive {F : Finset α} (hk : 0 < k)
    (hs : F ⊆ S) (hc : closure G S F = F) (hr : rank G F = k)
    (hq : (unlocked G N F).Nonempty) : 0 < defect G S N k := by
  rw [defect_group]
  apply Finset.sum_pos'
  · intro D hd
    split
    · rename_i ht
      have hpow : (1 : ℤ) ≤ 2 ^ (unlocked G N D).card := one_le_pow₀ (by norm_num)
      exact mul_nonneg (sub_nonneg.mpr hpow)
        (h.flat_gap (mem_powerset.mp hd) ht.1 hk).le
    · exact le_rfl
  · refine ⟨F,mem_powerset.mpr hs,?_⟩
    rw [ite_eq_left (And.intro hr hc)]
    have hne := (Finset.card_pos.mpr hq).ne'
    exact mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num : (1 : ℤ) < 2) hne))
      (h.flat_gap hs hr hk)

end Critical

/-- Equality at the single specialization y = 1 already forces heredity. -/
theorem hereditary_of_coefficients (G : IntervalGreedoid α) (E : Finset α)
    (b : Finset α → Finset α) (hb : Selects G E b) (he : CoefficientsAgree G E b) :
    HereditaryOn G E := by
  by_contra hn
  obtain ⟨k,F,hk,hlt,hs,hc,hr,hq,hmin⟩ := exists_minimal_unlocking_flat G E hn
  have h : Critical G E (singletons G E) (E \ singletons G E) b k :=
    ⟨rfl,rfl,hb,singleton_full G E b hb he,hmin,hlt⟩
  exact (h.defect_positive hk hs hc hr hq).ne' (h.defect_zero he)

#print axioms Critical.defect_positive
#print axioms hereditary_of_coefficients
end Knapp
