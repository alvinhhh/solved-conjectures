import PivotEfficiency

open Finset

namespace GLT

abbrev Voter (b : List ℕ) (m : ℕ) := Fin b.length ⊕ Fin m

def voteWeight (b : List ℕ) (m : ℕ) : Voter b m → ℕ
  | .inl i => b.get i
  | .inr _ => 1

def pivotIndicator (b : List ℕ) (m : ℕ) (T : ℤ) (i : Fin b.length)
    (S : Finset (Voter b m)) : ℚ :=
  if (∑ x ∈ S, voteWeight b m x : ℕ) < T ∧
      T ≤ (∑ x ∈ S, voteWeight b m x : ℕ) + (b.get i : ℤ) then 1 else 0


private theorem splitCoalitions (b : List ℕ) (m : ℕ) (i : Fin b.length)
    (f : Finset (Voter b m) → ℚ) :
    ∑ S ∈ (univ.erase (Sum.inl i : Voter b m)).powerset, f S =
      ∑ A ∈ (univ.erase i).powerset, ∑ U ∈ (univ : Finset (Fin m)).powerset,
        f (A.disjSum U) := by
  let P := (univ.erase i).powerset
  let Q := (univ : Finset (Fin m)).powerset
  refine Eq.trans ?_ (sum_product P Q (fun p => f (p.1.disjSum p.2)))
  refine sum_bij' (fun S _ => (S.toLeft, S.toRight)) (fun p _ => p.1.disjSum p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    refine mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr (subset_univ _)⟩
    intro x hx
    have h := (mem_erase.mp (mem_powerset.mp hS (mem_toLeft.mp hx))).1
    exact mem_erase.mpr ⟨fun e => h (congrArg Sum.inl e), mem_univ _⟩
  · intro p hp
    refine mem_powerset.mpr ?_
    intro x hx
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    have hi : i ∈ p.1 := by simpa using (mem_toLeft.mpr hx)
    exact (mem_erase.mp (mem_powerset.mp (mem_product.mp hp).1 hi)).1 rfl
  · exact fun _ _ => toLeft_disjSum_toRight
  · intro p _
    simp only [toLeft_disjSum, toRight_disjSum]
  · intro S _
    rw [toLeft_disjSum_toRight]

theorem coalitions_eq_marked (b : List ℕ) (m : ℕ) (T : ℤ) :
    (∑ i : Fin b.length, ∑ S ∈ (univ.erase (Sum.inl i : Voter b m)).powerset,
      pivotIndicator b m T i S * S.card.factorial *
        (Fintype.card (Voter b m) - 1 - S.card).factorial /
        (Fintype.card (Voter b m)).factorial) = markedShapley b m T := by

  unfold markedShapley
  refine sum_congr rfl fun i _ => ?_
  rw [splitCoalitions b m i]
  refine sum_congr rfl fun A hA => ?_
  have ha := card_le_card (mem_powerset.mp hA)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at ha
  rw [sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hrest : b.length + m - 1 - (A.card + k) = m - k + (b.length - 1 - A.card) := by
    have hi := i.isLt
    omega
  have hcard : Fintype.card (Voter b m) = b.length + m := by
    simp [Voter, Fintype.card_sum]
  let w : ℤ := (∑ x ∈ A, b.get x : ℕ) + (k : ℤ)
  let term : ℚ := (if w < T ∧ T ≤ w + b.get i then (1 : ℚ) else 0) *
    (k + A.card).factorial * (m - k + (b.length - 1 - A.card)).factorial /
      (m + b.length).factorial
  trans ∑ _U ∈ powersetCard k (univ : Finset (Fin m)), term
  · refine sum_congr rfl fun U hU => ?_
    have hu := (mem_powersetCard.mp hU).2
    have hw : (∑ x ∈ A.disjSum U, voteWeight b m x : ℕ) = (∑ x ∈ A, b.get x) + k := by
      rw [sum_disjSum]
      simp [voteWeight, hu]
    unfold pivotIndicator term w
    rw [hw, Nat.cast_add, card_disjSum, hu, hcard, hrest, Nat.add_comm A.card k,
      Nat.add_comm b.length m]
  · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold term w
    split <;> simp [mul_div_assoc, mul_assoc]

#print axioms coalitions_eq_marked

end GLT
