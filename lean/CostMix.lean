/-
Blends `a * Bz^r + (1 - a) * PGI^r`: definitions and the upper bound.
Source: Freixas and Kurz, arXiv:1411.0944, Definitions 1, 2, 4, 5, 8, 13, 14.
-/
import CostUpper
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CostGames

open Finset

/-! ### Definitions -/

/-- Definition 4: real nonnegative weights and a real positive quota represent the game. -/
def Weighted {α : Type*} (G : Game α) : Prop :=
  ∃ (q : ℝ) (w : α → ℝ), 0 < q ∧ (∀ i, 0 ≤ w i) ∧
    ∀ S : Finset α, G.win S = true ↔ q ≤ ∑ i ∈ S, w i

/-- Definition 5: the complement of every losing coalition wins. -/
def Strong {α : Type*} [Fintype α] [DecidableEq α] (G : Game α) : Prop :=
  ∀ S : Finset α, G.win S = false → G.win Sᶜ = true

/-- The blend `a * Bz^r + (1 - a) * PGI^r` of the raw Banzhaf and public good indices. -/
noncomputable def mix {α : Type*} [Fintype α] [DecidableEq α] (a : ℝ) (G : Game α) (i : α) : ℝ :=
  a * (bz G i : ℝ) + (1 - a) * (pgi G i : ℝ)

/-- The blend with multiplier `a` is monotone along every dominant ordered pair of `G`. -/
def LocallyMonotonic {α : Type*} [Fintype α] [DecidableEq α] (a : ℝ) (G : Game α) : Prop :=
  ∀ i j : α, Dominates G i j → mix a G j ≤ mix a G i

/-- The class `W` of simple weighted games, on voter sets `Fin k`. -/
def WeightedGames (k : ℕ) (G : Game (Fin k)) : Prop := Simple G ∧ Weighted G

/-- The class `W^s` of simple weighted games that are strong. -/
def StrongWeightedGames (k : ℕ) (G : Game (Fin k)) : Prop := Simple G ∧ Weighted G ∧ Strong G

/-- Definition 14: the `β ∈ [0, 1]` such that every blend with multiplier `a ∈ [β, 1]` is
locally monotonic on every game of the class `C` with at most `n` voters. -/
def thresholds (C : (k : ℕ) → Game (Fin k) → Prop) (n : ℕ) : Set ℝ :=
  {β | (0 ≤ β ∧ β ≤ 1) ∧ ∀ a : ℝ, β ≤ a → a ≤ 1 →
    ∀ k : ℕ, k ≤ n → ∀ G : Game (Fin k), C k G → LocallyMonotonic a G}

/-! ### Upper bound -/

section Upper

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `pgi_le_dset` without a lower bound on the number of voters (truncated subtraction). -/
theorem pgi_le_dset_all (G : Game α) {i j : α} (hij : i ≠ j) (h : Dominates G i j) :
    pgi G j ≤ pgi G i + (dset G i j).card * (Fintype.card α - 3) := by
  by_cases hn : 3 ≤ Fintype.card α
  · exact pgi_le_dset G hn hij h
  · have h1 := pgi_refined G hij h
    have h2 : ∑ S ∈ dset G i j, (Fintype.card α - 2 - S.card) = 0 :=
      Finset.sum_eq_zero fun S _ => by omega
    omega

/-- Any multiplier `a ∈ [0, 1]` with `(n - 3) / (n - 1) ≤ a` gives a locally monotonic blend
on every monotone game with at most `n` voters. -/
theorem locallyMonotonic_of_le (G : Game α) {n : ℕ} (hn : 2 ≤ n) (hk : Fintype.card α ≤ n)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ha : ((n : ℝ) - 3) / ((n : ℝ) - 1) ≤ a) :
    LocallyMonotonic a G := by
  intro i j h
  by_cases hij : i = j
  · rw [hij]
  have hp : pgi G j ≤ pgi G i + (dset G i j).card * (n - 3) :=
    (pgi_le_dset_all G hij h).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hk 3)) _)
  have hp' : (pgi G j : ℝ) ≤ (pgi G i : ℝ) + ((dset G i j).card : ℝ) * ((n - 3 : ℕ) : ℝ) := by
    exact_mod_cast hp
  have hb' : (bz G i : ℝ) = (bz G j : ℝ) + 2 * ((dset G i j).card : ℝ) := by
    exact_mod_cast bz_eq_add G hij h
  have hm : ((n - 3 : ℕ) : ℝ) ≤ a * (((n - 3 : ℕ) : ℝ) + 2) := by
    by_cases h3 : 3 ≤ n
    · have hc : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
        rw [Nat.cast_sub h3]
        norm_num
      have h3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
      have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have h4 := (div_le_iff₀ hpos).1 ha
      rw [hc]
      linarith
    · have hz : n - 3 = 0 := by omega
      rw [hz, Nat.cast_zero]
      linarith
  have hd : (0 : ℝ) ≤ ((dset G i j).card : ℝ) := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_left hp' (sub_nonneg.2 ha1)
  have h6 := mul_le_mul_of_nonneg_left hm hd
  unfold mix
  rw [hb']
  linarith

end Upper

/-- The claimed value lies in `[0, 1]`. -/
theorem value_le_one {n : ℕ} (hn : 2 ≤ n) :
    max 0 (((n : ℝ) - 3) / ((n : ℝ) - 1)) ≤ 1 := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine max_le zero_le_one ((div_le_iff₀ hpos).2 ?_)
  linarith

/-- The claimed value is an admissible threshold for every class of monotone games. -/
theorem value_mem_thresholds (C : (k : ℕ) → Game (Fin k) → Prop) {n : ℕ} (hn : 2 ≤ n) :
    max 0 (((n : ℝ) - 3) / ((n : ℝ) - 1)) ∈ thresholds C n := by
  refine ⟨⟨le_max_left _ _, value_le_one hn⟩, fun a ha ha1 k hk G _ => ?_⟩
  exact locallyMonotonic_of_le G hn ((Fintype.card_fin k).trans_le hk)
    ((le_max_left _ _).trans ha) ha1 ((le_max_right _ _).trans ha)

end CostGames

#print axioms CostGames.Weighted
#print axioms CostGames.Strong
#print axioms CostGames.mix
#print axioms CostGames.LocallyMonotonic
#print axioms CostGames.WeightedGames
#print axioms CostGames.StrongWeightedGames
#print axioms CostGames.thresholds
#print axioms CostGames.pgi_le_dset_all
#print axioms CostGames.locallyMonotonic_of_le
#print axioms CostGames.value_le_one
#print axioms CostGames.value_mem_thresholds
