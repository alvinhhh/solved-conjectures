import SpeciesBoard

/-!
# A matrix formula for the isomorphism-type series

Only sets of n occupied cells in a square of side 2n are tested. Simultaneous
row and column invariance means that a set is a union of cell orbits.
-/

namespace NormalDiagram

open Equiv

variable {V : Type}

def Mask (n : ℕ) (s : Perm V) (M : Set (V × V)) : Prop :=
  Nat.card M = n ∧ Test (cells M) ∧ RenameCells M M s

theorem card_cells [Fintype V] (n : ℕ) (M : Set (V × V)) :
    Nat.card M = n ↔ Nonempty (Fin n ≃ M) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_eq, Fintype.card_fin, eq_comm]

def maskEquiv [Fintype V] (n : ℕ) (s : Perm V) :
    {M : Set (V × V) // Mask n s M} ≃ MulAction.fixedBy (Board (Fin n) V) s where
  toFun M :=
    let b : Board (Fin n) V := ⟨M.val,(card_cells _ _).mp M.property.1,M.property.2.1⟩
    ⟨b,(board_action_iff b b s).mpr M.property.2.2⟩
  invFun b := ⟨b.val.val,(card_cells _ _).mpr b.val.property.1,b.val.property.2,
    (board_action_iff _ _ s).mp b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_masks (n : ℕ) [Fintype V] [DecidableEq V] :
    (∑ s : Perm V, Nat.card {M : Set (V × V) // Mask n s M}) =
      Nat.card (Orbits (Fin n) V) * (Fintype.card V).factorial := by
  classical
  let := Fintype.ofFinite (Board (Fin n) V)
  let := Fintype.ofFinite (Orbits (Fin n) V)
  calc
    _ = ∑ s : Perm V, Fintype.card (MulAction.fixedBy (Board (Fin n) V) s) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Nat.card_congr (maskEquiv n s), Nat.card_eq_fintype_card]
    _ = _ := by
      rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, Fintype.card_perm,
        Nat.card_eq_fintype_card]

/-- The raw coefficient identity, before exact division by the group order. -/
theorem square_sum (n : ℕ) :
    (∑ s : Perm (Bank (Fin n)), Nat.card {M : Set (Bank (Fin n) × Bank (Fin n)) // Mask n s M}) =
      Nat.card (Types (Fin n)) * (2*n).factorial := by
  rw [sum_masks,Nat.card_congr (boardEquiv (Fin n))]
  simp only [Bank,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm n 2]

theorem square_formula (n : ℕ) :
    Nat.card (Types (Fin n)) =
      (∑ s : Perm (Bank (Fin n)),
        Nat.card {M : Set (Bank (Fin n) × Bank (Fin n)) // Mask n s M}) / (2*n).factorial := by
  rw [square_sum,Nat.mul_div_cancel _ (Nat.factorial_pos _)]

end NormalDiagram
