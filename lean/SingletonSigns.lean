import SingletonRows
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

/-- A Sylvester sign table with a named column of ones. -/
def Table {α : Type} [Fintype α] [DecidableEq α] (H : α → α → ℝ) (e : α) : Prop :=
  (∀ i, H i e = 1) ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ j k, (∑ i, H i j * H i k) = if j = k then (Fintype.card α : ℝ) else 0

def twice {α : Type} (H : α → α → ℝ) (i j : Bool × α) :=
  if i.1 = true ∧ j.1 = true then -H i.2 j.2 else H i.2 j.2

theorem twice_table {α : Type} [Fintype α] [DecidableEq α]
    {H : α → α → ℝ} {e : α} (h : Table H e) : Table (twice H) (false, e) := by
  obtain ⟨hn, hb, ho⟩ := h
  refine ⟨fun i => by simp [twice, hn], ?_, ?_⟩
  · intro i j
    unfold twice
    rcases hb i.2 j.2 with h | h <;> rw [h] <;> split <;> simp
  · rintro ⟨b, j⟩ ⟨c, k⟩
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> cases c <;> by_cases hjk : j = k <;>
      simp [twice, neg_mul, mul_neg, sum_neg_distrib, ho, hjk, Fintype.card_prod,
        two_mul]

theorem signs (s : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α),
      Fintype.card α = 2^s ∧ ∃ (H : α → α → ℝ) (e : α), Table H e := by
  induction s with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, by simp, fun _ _ => 1, (), ?_⟩
    simp [Table]
  | succ s ih =>
    obtain ⟨α, inst, dec, hc, H, e, h⟩ := ih
    exact ⟨Bool × α, inferInstance, inferInstance,
      by simp [Fintype.card_prod, hc, pow_succ, Nat.mul_comm], _, _, twice_table h⟩

#print axioms Table
#print axioms twice
#print axioms twice_table
#print axioms signs
end SingletonRatio
