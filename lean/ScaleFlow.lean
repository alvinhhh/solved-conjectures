import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VoteScale
open Finset
variable {α : Type} [DecidableEq α]

private def fac (k : ℕ) : ℚ := k.factorial

private theorem fac_pred (k : ℕ) (hk : 0 < k) : (k : ℚ) * fac (k-1) = fac k := by
  cases k with
  | zero => contradiction
  | succ n => simp [fac, Nat.factorial_succ]

/-- The contribution at S for the edge labelled j. The potential enters with
opposite signs at the two endpoints of that edge. -/
private def flow (n : ℕ) (A P : Finset α → ℚ) (v : α → ℚ) (d : ℚ)
    (j : α) (S : Finset α) : ℚ :=
  v j * A S * fac S.card * fac (n-S.card) +
    if j ∈ S then -(fac (S.card-1) * fac (n-S.card) * P S)
    else fac S.card * fac (n-S.card-1) * (P S + d * A S)

private theorem pair_flow (n : ℕ) (A P : Finset α → ℚ) (v : α → ℚ) (d : ℚ)
    (j : α) (S : Finset α) (hj : j ∉ S) (hs : S.card < n)
    (h : d*A S + ((n-S.card : ℕ):ℚ)*v j*A S + ((S.card:ℚ)+1)*v j*A (insert j S)
      ≤ P (insert j S) - P S) :
    flow n A P v d j S + flow n A P v d j (insert j S) ≤ 0 := by
  simp only [flow, ite_eq_right hj, ite_eq_left (mem_insert_self j S), card_insert_of_notMem hj,
    Nat.add_sub_cancel]
  rw [show n-(S.card+1) = n-S.card-1 by omega, ← fac_pred (n-S.card) (by omega),
    ← fac_pred (S.card+1) (by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hw : 0 ≤ fac S.card * fac (n-S.card-1) := by unfold fac; positivity
  linear_combination mul_le_mul_of_nonneg_left h hw

private theorem sum_cases {U S : Finset α} (h : S ⊆ U) (x y : ℚ) :
    (∑ j ∈ U, if j ∈ S then x else y) =
      ((U.card-S.card : ℕ) : ℚ) * y + (S.card : ℚ) * x := by
  rw [← sum_sdiff h]
  have ho : ∀ j ∈ U \ S, (if j ∈ S then x else y) = y :=
    fun j hj => ite_eq_right (mem_sdiff.mp hj).2
  have hi : ∀ j ∈ S, (if j ∈ S then x else y) = x :=
    fun _ hj => ite_eq_left hj
  rw [sum_congr rfl ho, sum_congr rfl hi, sum_const, sum_const,
    card_sdiff_of_subset h, nsmul_eq_mul, nsmul_eq_mul]

/-- All interior potential terms cancel at a vertex. Only the top vertex
needs the extra term, and the bottom uses nonnegativity of the potential. -/
private theorem vertex_flow (U : Finset α) (A P : Finset α → ℚ) (v : α → ℚ) (d C : ℚ)
    (h0 : 0 ≤ P ∅) (h1 : P U + d*A U ≤ ((U.card:ℚ)+1)*C)
    (S : Finset α) (hs : S ⊆ U) :
    ((∑ j ∈ U, v j)+d) * (A S * fac S.card * fac (U.card-S.card)) ≤
      (∑ j ∈ U, flow U.card A P v d j S) +
        (if S = U then C * fac (U.card+1) else 0) := by
  have hin : (S.card : ℚ) * fac (S.card-1) * fac (U.card-S.card) * P S ≤
      fac S.card * fac (U.card-S.card) * P S := by
    by_cases he : S = ∅
    · subst S
      simp only [card_empty, Nat.cast_zero, zero_mul, Nat.sub_zero]
      exact mul_nonneg (by unfold fac; positivity) h0
    · rw [fac_pred _ (card_pos.mpr (nonempty_iff_ne_empty.mpr he))]
  have hout : fac S.card * fac (U.card-S.card) * (P S+d*A S) ≤
      ((U.card-S.card : ℕ) : ℚ) * fac (U.card-S.card-1) * fac S.card * (P S+d*A S) +
      (if S = U then C * fac (U.card+1) else 0) := by
    by_cases he : S = U
    · subst S
      rw [ite_eq_left rfl, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul,
        zero_add, show fac 0 = 1 by rfl, mul_one, ← fac_pred (U.card+1) (by omega),
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hf : 0 ≤ fac U.card := by unfold fac; positivity
      linear_combination mul_le_mul_of_nonneg_left h1 hf
    · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
      rw [ite_eq_right he, add_zero, fac_pred _ (Nat.sub_pos_of_lt hlt), mul_comm (fac S.card)]
  unfold flow
  rw [sum_add_distrib, sum_cases hs, ← sum_mul, ← sum_mul, ← sum_mul]
  linear_combination hin + hout

/-- Sum the local inequalities with the factorial weights of the predecessor
sets of a distinguished voter in a uniform random order. -/
theorem charge_flow (U : Finset α) (A P : Finset α → ℚ) (v : α → ℚ) (d C : ℚ)
    (h0 : 0 ≤ P ∅) (h1 : P U + d*A U ≤ ((U.card:ℚ)+1)*C)
    (hedge : ∀ S ⊆ U, ∀ j ∈ U, j ∉ S →
      d*A S + ((U.card - S.card:ℕ):ℚ)*v j*A S + ((S.card:ℚ)+1)*v j*A (insert j S)
        ≤ P (insert j S) - P S) :
    ((∑ j ∈ U, v j)+d) * (∑ S ∈ U.powerset,
      A S * S.card.factorial * (U.card - S.card).factorial / (U.card+1).factorial) ≤ C := by
  have hj : ∀ j ∈ U, (∑ S ∈ U.powerset, flow U.card A P v d j S) ≤ 0 := by
    intro j h
    have hp : U.powerset = (insert j (U.erase j)).powerset := by rw [insert_erase h]
    rw [hp, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
    apply sum_nonpos
    intro S hS
    have hs := mem_powerset.mp hS
    have hno : j ∉ S := fun hj' => notMem_erase _ _ (hs hj')
    have hsub := hs.trans (erase_subset j U)
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun e => hno (e.symm ▸ h)⟩)
    exact pair_flow _ _ _ _ _ j S hno hlt (hedge S hsub j h hno)
  have hsum := sum_le_sum (s := U.powerset)
    (fun S hS => vertex_flow U A P v d C h0 h1 S (mem_powerset.mp hS))
  rw [← mul_sum, sum_add_distrib, sum_comm, sum_ite_eq',
    ite_eq_left (mem_powerset.mpr (Subset.refl U))] at hsum
  rw [← sum_div, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (U.card+1))]
  exact hsum.trans (add_le_of_nonpos_left (sum_nonpos hj))

#print axioms charge_flow
end VoteScale
