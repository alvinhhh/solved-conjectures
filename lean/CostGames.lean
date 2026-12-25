/-
Interface for the cost of local monotonicity of (Bz^r, PGI^r).
Source problem: Freixas and Kurz, arXiv:1411.0944, Section 6, Conjecture 1.

Voters form an arbitrary finite type `α`.  A game is a monotone Boolean function on
coalitions; `Simple` records the usual normalisation, which the upper bound never uses.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CostGames

open Finset

/-- A monotone Boolean game on the voter set `α`. -/
structure Game (α : Type*) where
  /-- `win S = true` means that the coalition `S` is winning. -/
  win : Finset α → Bool
  /-- Supersets of winning coalitions are winning. -/
  mono : ∀ ⦃S T : Finset α⦄, S ⊆ T → win S = true → win T = true

/-- The empty coalition loses and the grand coalition wins. -/
def Simple {α : Type*} [Fintype α] (G : Game α) : Prop :=
  G.win ∅ = false ∧ G.win univ = true

section Basic

variable {α : Type*} [DecidableEq α]

/-- `i` dominates `j`: for every coalition `T` avoiding both voters,
if `T ∪ {j}` wins then `T ∪ {i}` wins. -/
def Dominates (G : Game α) (i j : α) : Prop :=
  ∀ T : Finset α, i ∉ T → j ∉ T → G.win (insert j T) = true → G.win (insert i T) = true

/-- `S` is a swing for `i`: `i ∈ S`, `S` wins and `S \ {i}` loses. -/
def Swing (G : Game α) (i : α) (S : Finset α) : Prop :=
  i ∈ S ∧ G.win S = true ∧ G.win (S.erase i) = false

/-- `S` is minimal winning: it wins and every single removal loses. -/
def MinWin (G : Game α) (S : Finset α) : Prop :=
  G.win S = true ∧ ∀ k ∈ S, G.win (S.erase k) = false

instance decidableSwing (G : Game α) (i : α) : DecidablePred (Swing G i) := fun S => by
  unfold Swing; infer_instance

instance decidableMinWin (G : Game α) : DecidablePred (MinWin G) := fun S => by
  unfold MinWin; infer_instance

/-- Single removals suffice: by monotonicity every proper subset loses. -/
theorem minWin_iff_ssubset (G : Game α) (S : Finset α) :
    MinWin G S ↔ G.win S = true ∧ ∀ T, T ⊂ S → G.win T = false := by
  constructor
  · rintro ⟨hS, h⟩
    refine ⟨hS, fun T hT => ?_⟩
    obtain ⟨k, hkS, hkT⟩ := Finset.exists_of_ssubset hT
    cases hw : G.win T with
    | false => rfl
    | true =>
      have := G.mono (Finset.subset_erase.2 ⟨hT.1, hkT⟩) hw
      rw [h k hkS] at this
      exact this.symm
  · rintro ⟨hS, h⟩
    exact ⟨hS, fun k hk => h _ (Finset.erase_ssubset hk)⟩

/-- The weighted game `[q; w]`: a coalition wins iff its weight is at least `q`. -/
def weighted (q : ℕ) (w : α → ℕ) : Game α where
  win S := decide (q ≤ ∑ k ∈ S, w k)
  mono S T hST hS := by
    have h := of_decide_eq_true hS
    exact decide_eq_true (h.trans (Finset.sum_le_sum_of_subset hST))

omit [DecidableEq α] in
theorem weighted_win (q : ℕ) (w : α → ℕ) (S : Finset α) :
    (weighted q w).win S = true ↔ q ≤ ∑ k ∈ S, w k := by
  simp [weighted]

/-- In a weighted game a voter with at least as much weight dominates. -/
theorem weighted_dominates (q : ℕ) (w : α → ℕ) {i j : α} (h : w j ≤ w i) :
    Dominates (weighted q w) i j := by
  intro T hi hj hT
  rw [weighted_win, Finset.sum_insert hj] at hT
  rw [weighted_win, Finset.sum_insert hi]
  exact hT.trans (Nat.add_le_add_right h _)

end Basic

section Indices

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Raw Banzhaf score: the number of coalitions that are a swing for `i`. -/
def bz (G : Game α) (i : α) : ℕ := (univ.filter fun S : Finset α => Swing G i S).card

/-- Raw public good index: the number of minimal winning coalitions containing `i`. -/
def pgi (G : Game α) (i : α) : ℕ :=
  (univ.filter fun S : Finset α => i ∈ S ∧ MinWin G S).card

/-- The coalitions avoiding `i` and `j` that win with `i` and lose with `j`. -/
def dset (G : Game α) (i j : α) : Finset (Finset α) :=
  univ.filter fun T => i ∉ T ∧ j ∉ T ∧ G.win (insert i T) = true ∧ G.win (insert j T) = false

end Indices

end CostGames

#print axioms CostGames.Game
#print axioms CostGames.Simple
#print axioms CostGames.Dominates
#print axioms CostGames.Swing
#print axioms CostGames.MinWin
#print axioms CostGames.minWin_iff_ssubset
#print axioms CostGames.weighted
#print axioms CostGames.weighted_win
#print axioms CostGames.weighted_dominates
#print axioms CostGames.bz
#print axioms CostGames.pgi
#print axioms CostGames.dset
