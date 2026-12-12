import PackelDefs

namespace Packel
open Finset
variable {α : Type} [DecidableEq α]

private theorem minimal_need {w : α → ℕ} {T l : ℕ} {S : Finset α}
    (h : minimal w T S l) : l = need w T S := by
  obtain ⟨hwin, hunit, _⟩ := h
  unfold need
  omega

/-- For a fixed marked subset, all minimal winning coalitions use the
same number of units. The labels of those units are free to vary. -/
private theorem sum_unit_fibers (w : α → ℕ) (m T : ℕ) (S : Finset α) (f : ℕ → ℚ) :
    (∑ U ∈ (univ : Finset (Fin m)).powerset,
      if minimal w T S U.card then f U.card else 0) =
    count w m T S * f (need w T S) := by
  unfold count
  by_cases hv : valid w m T S
  · rw [ite_eq_left hv]
    calc
      _ = ∑ U ∈ (univ : Finset (Fin m)).powerset,
          if U.card = need w T S then f (need w T S) else 0 := by
        refine sum_congr rfl ?_
        intro U _
        by_cases h : U.card = need w T S
        · rw [ite_eq_left h, h, ite_eq_left hv.2]
        · have hno : ¬ minimal w T S U.card := fun hmin => h (minimal_need hmin)
          rw [ite_eq_right hno, ite_eq_right h]
      _ = _ := by
        rw [← sum_filter, ← powersetCard_eq_filter, sum_const, card_powersetCard,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [ite_eq_right hv, zero_mul]
    refine sum_eq_zero ?_
    intro U _
    apply ite_eq_right
    intro hmin
    have hm : U.card ≤ m := by simpa using card_le_univ U
    have heq := minimal_need hmin
    rw [heq] at hm hmin
    exact hv ⟨hm, hmin⟩

variable [Fintype α]

/-- Aggregate Deegan–Packel power of the marked voters, averaging their
share over all minimal winning coalitions of labelled voters. -/
def power (w : α → ℕ) (m T : ℕ) : ℚ :=
  (∑ S ∈ (univ : Finset α).powerset, ∑ U ∈ (univ : Finset (Fin m)).powerset,
    if minimal w T S U.card then (S.card : ℚ) / ((S.card : ℚ) + U.card) else 0) /
  (∑ S ∈ (univ : Finset α).powerset, ∑ U ∈ (univ : Finset (Fin m)).powerset,
    if minimal w T S U.card then (1 : ℚ) else 0)

theorem power_grouped (w : α → ℕ) (m T : ℕ) :
    power w m T = markedTotal w m T / groupsTotal w m T := by
  unfold power markedTotal groupsTotal
  congr 1
  · refine sum_congr rfl ?_
    intro S _
    exact (sum_unit_fibers w m T S (fun l => (S.card : ℚ) / ((S.card : ℚ) + l))).trans
      (by unfold mass; ring)
  · refine sum_congr rfl ?_
    intro S _
    exact (sum_unit_fibers w m T S (fun _ => 1)).trans (mul_one _)

theorem groups_positive (w : α → ℕ) (m T : ℕ) (ht : 0 < T)
    (hu : T ≤ m + ∑ i, w i) : 0 < groupsTotal w m T := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  let T := t.succ
  let P : ℕ → Prop := fun n =>
    ∃ S : Finset α, S.card = n ∧ T ≤ m + ∑ i ∈ S, w i
  have hp : ∃ n, P n := ⟨_, univ, rfl, hu⟩
  obtain ⟨S, hc, hw⟩ := Nat.find_spec hp
  have hm : need w T S ≤ m := by unfold need; omega
  have hv : valid w m T S := by
    refine ⟨hm, ?_, ?_, ?_⟩
    · unfold need
      omega
    · unfold need
      omega
    · intro i hi
      have hlt : (S.erase i).card < Nat.find hp := by
        rw [← hc]
        exact card_erase_lt_of_mem hi
      by_contra h
      exact Nat.find_min hp hlt ⟨S.erase i, rfl, by omega⟩
  unfold groupsTotal
  refine sum_pos' ?_ ⟨S, mem_powerset.mpr (subset_univ _), ?_⟩
  · intro S' _
    unfold count
    split <;> positivity
  · unfold count
    rw [ite_eq_left hv]
    exact_mod_cast Nat.choose_pos hm

#print axioms power_grouped
#print axioms groups_positive
end Packel
