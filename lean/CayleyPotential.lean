import CayleyAlphabet
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum

/-! A split pair has two orientations and two possible chain lengths.
For a fixed diagonal and length, the offset can only decrease. -/
set_option autoImplicit false
noncomputable section
namespace CayleyAvoid
open Finset
open scoped Classical

abbrev Choice := Same ⊕ (Σ _ : Bool × Tag, ℕ)

def choices (s : Limit) : Finset Choice :=
  (univ : Finset Same).disjSum
    ((univ : Finset (Bool × Tag)).sigma fun t => range (s t.2 + 1))

def readChoice (s : Limit) : Choice → Pair × Limit
  | .inl z => (together z,s)
  | .inr ⟨(b,t),k⟩ => (separated b t k, Function.update s t k)

def moves (s : Limit) := (choices s).image (readChoice s)
def weight (s : Limit) : ℕ := 4 ^ (∑ t, s t)

theorem geometric (a c : ℕ) :
    3 * ∑ k ∈ range (c + 1), (4 : ℕ) ^ (k + a) ≤ 4 * 4 ^ (c + a) := by
  induction c with
  | zero =>
    rw [sum_range_succ, sum_range_zero]
    omega
  | succ c ih =>
    rw [sum_range_succ, Nat.succ_add, pow_succ]
    omega

theorem choose_weight (s : Limit) (t : Tag) :
    3 * ∑ k ∈ range (s t + 1), weight (Function.update s t k) ≤ 4 * weight s := by
  unfold weight
  have he : ∑ i, s i = s t + ∑ i ∈ univ \ {t}, s i := by
    simpa only [Function.update_eq_self] using
      (sum_update_of_mem (mem_univ t) s (s t))
  simp only [sum_update_of_mem (mem_univ t), he]
  exact geometric _ _

theorem moves_weight (s : Limit) : ∑ p ∈ moves s, weight p.2 ≤ 682 * weight s := by
  unfold moves
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)) ?_
  rw [choices, sum_disjSum, sum_sigma]
  have h : 3 * ∑ t : Bool × Tag, ∑ k ∈ range (s t.2 + 1),
      weight (Function.update s t.2 k) ≤ 124 * (4 * weight s) := by
    rw [mul_sum]
    refine (sum_le_sum (fun t _ => choose_weight s t.2)).trans ?_
    simp [Tag,Fintype.card_prod]
  simp only [readChoice, sum_const, card_univ, smul_eq_mul]
  have hc : Fintype.card Same = 512 := by simp [Same,Fintype.card_prod]
  rw [hc]
  omega

theorem initial_sum : ∑ t, limit t = 450 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ b : Bool, ∑ d : Fin 31, limit (b,d) = 225 := by
    intro b
    change ∑ d : Fin 31, min d.val (30 - d.val) = 225
    decide
  simp [h]

set_option exponentiation.threshold 1100 in
theorem weight_le : weight limit ≤ 2 ^ 1058 := by
  rw [weight,initial_sum,show 4 = 2^2 by rfl,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

end CayleyAvoid
