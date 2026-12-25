import VoteGrid

namespace RigidVote

variable {r : ℕ}

def mass (w : Fin r × Fin r → ℤ) (S : Finset (Fin r × Fin r)) : ℤ :=
  ∑ p ∈ S, w p

/-- Give each first-row cell one extra vote after scaling by twice the
grid size. A further voter of weight `r` brings precisely the coalitions
of base mass at least `T` up to quota. Among coalitions of mass exactly
`T`, only the first row can reach quota on its own. -/
theorem weighted (r : ℕ) (hr : 3 ≤ r) :
    ∃ (w W : Fin r × Fin r → ℤ) (T Q : ℤ) (i : Fin r),
      0 < T ∧ 0 < Q ∧ (∀ p, (r : ℤ) ≤ W p) ∧
      (∀ s, mass w s = T ↔ (∃ a, s = row a) ∨ (∃ b, s = col b)) ∧
      (∀ s, Q ≤ mass W s + (r : ℤ) ↔ T ≤ mass w s) ∧
      (∀ s, Q ≤ mass W s ↔ T < mass w s ∨ s = row i) := by
  obtain ⟨w, T, hT, hw, he⟩ := magic r hr
  change ∀ s, mass w s = T ↔ (∃ a, s = row a) ∨ (∃ b, s = col b) at he
  let i : Fin r := ⟨0, by omega⟩
  let W := fun p => 2 * (r : ℤ) * w p + if p ∈ row i then 1 else 0
  let Q := 2 * (r : ℤ) * T + r
  have gap (x y : ℤ) (h : x < y) :
      2 * (r : ℤ) * x + 2 * r ≤ 2 * (r : ℤ) * y := by
    have hxy : x + 1 ≤ y := by omega
    have H := Int.mul_le_mul_of_nonneg_left hxy (show (0 : ℤ) ≤ 2 * r by omega)
    rwa [Int.mul_add, Int.mul_one] at H
  have total (s : Finset (Fin r × Fin r)) :
      mass W s = 2 * (r : ℤ) * mass w s + (s ∩ row i).card := by
    unfold W mass
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter]
  have cap (s : Finset (Fin r × Fin r)) : (s ∩ row i).card ≤ r := by
    exact (Finset.card_le_card Finset.inter_subset_right).trans (card_row i).le
  refine ⟨w, W, T, Q, i, hT, ?_, ?_, he, ?_, ?_⟩
  · have h := gap 0 T hT
    rw [Int.mul_zero] at h
    unfold Q
    omega
  · intro p
    have h := gap 0 (w p) (hw p)
    rw [Int.mul_zero] at h
    unfold W
    split <;> omega
  · intro s
    rw [total]
    unfold Q
    have := cap s
    rcases lt_trichotomy (mass w s) T with h | h | h
    · have := gap _ _ h
      omega
    · rw [h]
      omega
    · have := gap _ _ h
      omega
  · intro s
    rw [total]
    unfold Q
    have := cap s
    constructor
    · intro h
      rcases lt_trichotomy (mass w s) T with hs | hs | hs
      · have := gap _ _ hs
        omega
      · right
        rw [hs] at h
        have hcard : s.card = r := by
          rcases (he s).mp hs with ⟨a, rfl⟩ | ⟨b, rfl⟩
          · exact card_row a
          · exact card_col b
        have h₁ : s ∩ row i = s :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h₂ : s ∩ row i = row i :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [card_row]; omega)
        exact h₁.symm.trans h₂
      · exact Or.inl hs
    · rintro (h | rfl)
      · have := gap _ _ h
        omega
      · have hi : mass w (row i) = T := (he _).mpr (Or.inl ⟨i, rfl⟩)
        simp [hi, card_row]

end RigidVote

#print axioms RigidVote.mass
#print axioms RigidVote.weighted
