import SSIDefs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace SSI
open Finset

private theorem coeff_pair (n k : ℕ) (h : k ≤ n) :
    coeff (n + 2) k + coeff (n + 2) (k + 1) =
      1 / (((n : ℝ) + 1) * (Nat.choose n k : ℝ)) := by
  have hn : (0 : ℝ) < (n + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : (0 : ℝ) < ((n : ℝ) + 1) * (Nat.choose n k : ℝ) :=
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      (Nat.cast_pos.mpr (Nat.choose_pos h))
  rw [coeff, coeff, ← add_div, div_eq_div_iff hn.ne' hd.ne',
    show n + 2 - 1 - k = n - k + 1 by omega,
    show n + 2 - 1 - (k + 1) = n - k by omega,
    Nat.factorial_succ (n - k), Nat.factorial_succ k,
    Nat.factorial_succ (n + 1), Nat.factorial_succ n,
    ← Nat.choose_mul_factorial_mul_factorial h]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h]
  ring

variable {α : Type} [DecidableEq α] [Fintype α]

private theorem split_predecessors (i j : α) (hne : i ≠ j) (f : Finset α → ℝ) :
    (∑ S ∈ (univ.erase i).powerset, f S) =
      ∑ S ∈ ((univ.erase i).erase j).powerset, (f S + f (insert j S)) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm, mem_univ j⟩
  have he := sum_powerset_insert (notMem_erase j (univ.erase i)) f
  rw [insert_erase hj, ← sum_add_distrib] at he
  exact he

private theorem phi_pair (f : Game α) (i j : α) (hne : i ≠ j) :
    phi f i - phi f j = ∑ S ∈ ((univ.erase i).erase j).powerset,
      (coeff (Fintype.card α) S.card + coeff (Fintype.card α) (S.card + 1)) *
        (f (insert i S) - f (insert j S)) := by
  rw [phi, phi, split_predecessors i j hne, split_predecessors j i hne.symm,
    show (univ.erase j).erase i = (univ.erase i).erase j from erase_right_comm,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro S hS
  have hs := mem_powerset.mp hS
  have hj : j ∉ S := fun h => notMem_erase _ _ (hs h)
  have hi : i ∉ S := fun h => notMem_erase _ _ (mem_erase.mp (hs h)).2
  rw [card_insert_of_notMem hj, card_insert_of_notMem hi, insert_comm i j S]
  ring

/-- A family of size-r coalitions strictly separating two voters gives a
lower bound for their Shapley value difference under either quota convention. -/
theorem pair_lower (n r : ℕ) (hc : Fintype.card α = n+2) (w : α → ℝ) (s : Bool)
    (q : ℝ) (i j : α) (hne : i ≠ j) (hij : w j ≤ w i) (F : Finset (Finset α))
    (hsub : ∀ S ∈ F, i ∉ S ∧ j ∉ S ∧ S.card = r)
    (hcross : ∀ S ∈ F, W w S + w j < q ∧ q < W w S + w i) :
    (F.card : ℝ) / (((n:ℝ)+1) * (Nat.choose n r : ℝ)) ≤
      phi (V s w q) i - phi (V s w q) j := by
  let A := (univ.erase i).erase j
  have ha : A.card = n := by
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm, mem_univ j⟩
    rw [show A = (univ.erase i).erase j from rfl, card_erase_of_mem hj,
      card_erase_of_mem (mem_univ i), card_univ, hc]
    omega
  have hF : F ⊆ A.powerset := by
    intro S hS
    obtain ⟨hi, hj, _⟩ := hsub S hS
    exact mem_powerset.mpr fun x hx => mem_erase.mpr
      ⟨fun e => hj (e ▸ hx), mem_erase.mpr ⟨fun e => hi (e ▸ hx), mem_univ x⟩⟩
  let g := fun S : Finset α =>
    (coeff (n + 2) S.card + coeff (n + 2) (S.card + 1)) *
      (V s w q (insert i S) - V s w q (insert j S))
  rw [phi_pair _ i j hne, hc]
  calc
    _ = ∑ _S ∈ F, 1 / (((n : ℝ) + 1) * (Nat.choose n r : ℝ)) := by
      rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ = ∑ S ∈ F, g S := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hi, hj, hr⟩ := hsub S hS
      obtain ⟨hl, hu⟩ := hcross S hS
      have hk := card_le_card (mem_powerset.mp (hF hS))
      rw [ha, hr] at hk
      have ti : test s q (W w (insert i S)) := by
        rw [W, sum_insert hi, add_comm]
        cases s
        · exact hu.le
        · exact hu
      have tj : ¬test s q (W w (insert j S)) := by
        rw [W, sum_insert hj, add_comm]
        cases s
        · exact not_le.mpr hl
        · exact not_lt.mpr hl.le
      dsimp only [g, V]
      rw [hr, coeff_pair n r hk, ite_eq_left ti, ite_eq_right tj, sub_zero, mul_one]
    _ ≤ ∑ S ∈ A.powerset, g S := by
      apply sum_le_sum_of_subset_of_nonneg hF
      intro S hS _
      have hs := mem_powerset.mp hS
      have hj : j ∉ S := fun h => notMem_erase _ _ (hs h)
      have hi : i ∉ S := fun h => notMem_erase _ _ (mem_erase.mp (hs h)).2
      have hw : W w (insert j S) ≤ W w (insert i S) := by
        rw [W, W, sum_insert hj, sum_insert hi]
        exact add_le_add_left hij _
      have ht : test s q (W w (insert j S)) → test s q (W w (insert i S)) := by
        cases s
        · exact fun h => le_trans h hw
        · exact fun h => lt_of_lt_of_le h hw
      have hcoeff (k : ℕ) : 0 ≤ coeff (n + 2) k :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      apply mul_nonneg (add_nonneg (hcoeff _) (hcoeff _)) (sub_nonneg.mpr _)
      unfold V
      split_ifs with hlow hhigh
      · exact le_rfl
      · exact (hhigh (ht hlow)).elim
      · exact zero_le_one
      · exact le_rfl

end SSI

#print axioms SSI.pair_lower
