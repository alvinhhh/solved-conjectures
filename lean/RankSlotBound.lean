import RankDepth

/-! Approval tests read directly from the reserved slots in a ballot. -/

set_option autoImplicit false

noncomputable section
namespace RankElection
open RankCuts
open scoped Classical

variable {s : ℕ} {P : Poll s} {d e : ℕ}

theorem Top.mono {v : Voter s} {x : Name s} (h : Top P v d x) (hd : d ≤ e) :
    Top P v e x := Nat.lt_of_lt_of_le h hd

private theorem reserved {a b : ℕ} (h : d ≤ b) (p : Prop) [Decidable p] :
    (if p then a else b) < d ↔ p ∧ a < d := by
  by_cases hp : p <;> simp [hp, Nat.not_lt.mpr h]

theorem Layout.row (h : Layout P) (hd : d ≤ finish s + 1) (v : Voter s) (j : Row s) :
    Top P v d (rowName j) ↔ j = v.1 ∧ rowPos v < d := by
  rw [rowName, h.core v d hd, position, reserved hd]

theorem Layout.next (h : Layout P) (hd : d ≤ finish s + 1) (v : Voter s) (j : Row s) :
    Top P v d (nextName j) ↔ j = dest v ∧ nextPos v < d := by
  rw [nextName, h.core v d hd, position, reserved hd]

theorem Layout.probe (h : Layout P) (hd : d ≤ finish s + 1) (v : Voter s) (t : Test s) :
    Top P v d (testName t) ↔ early t v ∧ testPos t < d := by
  rw [testName, h.core v d hd, position, reserved hd]

theorem Layout.test_cut (h : Layout P) (t : Test s) (v : Voter s) (r : Cut) :
    Top P v (limit s r) (testName t) ↔ early t v ∧ stage (side t.1) ≤ stage r := by
  rw [h.probe (Nat.le_succ_of_le (limit_le s r)), testPos_cut]

theorem Layout.pad_owner (h : Layout P) (hd : d ≤ finish s + 1) (v u : Voter s)
    (i : Fin (finish s + 1)) (ht : Top P v d (.inr (u,i))) : u = v :=
  h.pad v u i (ht.mono hd)

theorem Layout.row_approved (h : Layout P) (v : Voter s) (hd : rowPos v < d) :
    Top P v d (rowName v.1) := by
  have hp : rowPos v ≤ finish s := by unfold rowPos; split <;> omega
  have ht := (h.row (Nat.succ_le_succ hp) v v.1).mpr ⟨rfl, Nat.lt_succ_self _⟩
  exact ht.mono hd

theorem Layout.next_approved (h : Layout P) (v : Voter s) (hd : nextPos v < d) :
    Top P v d (nextName (dest v)) := by
  have hp : nextPos v ≤ finish s := by
    unfold nextPos
    rcases zone v with _ | (_ | i)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _)
  have ht := (h.next (Nat.succ_le_succ hp) v (dest v)).mpr ⟨rfl, Nat.lt_succ_self _⟩
  exact ht.mono hd

end RankElection
