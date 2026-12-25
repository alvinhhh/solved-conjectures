import ArrivalLayers

/-! In each row, the missing original edges and the trailing edges add up to
exactly n. Every trailing vertex has d neighbors, whichever side it faces. -/
namespace Arrivals
open Finset
open scoped Classical

variable {n d : ℕ}

private theorem terminal (g : Net (Fin n)) (i j : Fin n) (a : Fin d) :
    (∑ y, if board d g (.inl (.inr (i,j,a))) y then 1 else 0) = (d : ℕ) := by
  by_cases h : g i j
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, board, within, cross, h, ite_and]
    rw [sum_comm]
    simp
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, board, within, cross, h, ite_and]
    rw [sum_comm]
    simp

private theorem extra (g : Net (Fin n)) (i : Fin n) (a b : Fin d) :
    (∑ y : Back n d, if cross g (.inr y) (i,a,b) then 1 else 0) =
    (∑ j, if ¬g i j then 1 else 0 : ℕ) := by
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [sum_eq_single a]
    · simp [cross]
    · intro x _ hx
      simp [cross, hx]
    · simp
  · intro u _ hu
    simp [cross, hu]
  · simp

private theorem direct (g : Net (Fin n)) (i : Fin n) (a : Pair d) :
    (∑ y : Fin n × Pair d, if board d g (.inr (i,a)) (.inr y) then 1 else 0) =
    (∑ j, if g i j then 1 else 0 : ℕ) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  by_cases h : g i j <;> simp [board, h]

private theorem middle (g : Net (Fin n)) (hd : n ≤ d) (i : Fin n) (a b : Fin d) :
    (∑ y, if board d g (.inr (i,a,b)) y then 1 else 0) = (d : ℕ) := by
  rw [Fintype.sum_sum_type, direct, Fintype.sum_sum_type]
  change ((∑ x : Fin (d-n), if cross g (.inl x) (i,a,b) then 1 else 0) +
    (∑ y : Back n d, if cross g (.inr y) (i,a,b) then 1 else 0)) + _ = d
  rw [extra, add_assoc, ← sum_add_distrib]
  have ones (j : Fin n) :
      (if ¬g i j then 1 else 0) + (if g i j then 1 else 0) = (1 : ℕ) := by
    by_cases h : g i j <;> simp [h]
  simp only [ones]
  simp [cross, Nat.sub_add_cancel hd]

theorem row_count (g : Net (Fin n)) (hd : n ≤ d) (x : Site n d) :
    (∑ y, if board d g x y then 1 else 0) = profile (false, x) := by
  rcases x with (r|⟨i,j,a⟩)|⟨i,a,b⟩
  · simp [Fintype.sum_sum_type, board, cross, within, profile, phase, Pair]
  · simpa [profile, phase] using terminal g i j a
  · simpa [profile, phase] using middle g hd i a b

theorem board_degree {g : Net (Fin n)} (hd : n ≤ d) (hg : ∀ i j, g i j ↔ g j i) :
    degree (board d g) = profile := by
  funext v
  rcases v with ⟨b,x⟩
  cases b
  · exact row_count g hd x
  · change (∑ y, if board d g y x then 1 else 0) = profile (false,x)
    rw [← row_count g hd x]
    apply sum_congr rfl
    intro y _
    simp only [mirror hg y x]

end Arrivals

#print axioms Arrivals.row_count
#print axioms Arrivals.board_degree
