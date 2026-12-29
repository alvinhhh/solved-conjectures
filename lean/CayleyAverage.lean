import CayleyRun
import CayleyDesign
import CayleySlots
import CayleyWeights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Permuting a uniform word by any fixed assignment of slots preserves
the counting measure. For each fixed word the slots on two selected
copies of each repeated letter can instead be counted first.
-/

set_option autoImplicit false
noncomputable section
namespace CayleyAvoid
open Finset
open scoped Classical

variable {n r : ℕ}

def admissible (r : ℕ) : Finset (Fin r → Pair) := univ.filter Good

theorem admissible_card (r : ℕ) :
    (admissible r).card ≤ 2 ^ 1058 * 682 ^ r := by
  have hw (s : Limit) : 1 ≤ weight s := Nat.succ_le_of_lt (by unfold weight; positivity)
  have h := card_accepted_le moves weight 682 hw moves_weight limit (admissible r)
    (fun a ha => good_accepted a (mem_filter.mp ha).2)
  exact h.trans (Nat.mul_le_mul_right _ weight_le)

theorem admissible_bound (r : ℕ) :
    ((admissible r).card : ℝ) ≤
      2 ^ 1058 * (2 / 3 : ℝ)^r * Fintype.card (Fin r → Pair) := by
  have hc : Fintype.card (Fin r → Pair) = 1024 ^ r := by
    rw [Fintype.card_pi_const]; norm_num [Pair, Slot, Fintype.card_prod]
  calc
    _ ≤ (2 : ℝ)^1058 * 682^r := by exact_mod_cast admissible_card r
    _ ≤ _ := by
      rw [hc, Nat.cast_pow, mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (by positivity)

def survives (f : Word (Fin n)) : Finset (Fin n → Slot) :=
  univ.filter fun z => ¬ First (reindex (order z) f).val

theorem survives_le (f : Word (Fin n)) :
    ((survives f).card : ℝ) ≤
      2 ^ 1058 * score true f * Fintype.card (Fin n → Slot) := by
  obtain ⟨a,b,ha,hab,h⟩ := exists_design f
  let r := (heavy f.val).card
  let e := factor a b h
  let A := (admissible r) ×ˢ (univ : Finset (Remaining a b → Slot))
  have hs : (survives f).image e ⊆ A := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,mem_univ _⟩
    rw [show e z = factor a b h z from rfl, factor_fst]
    exact good_of_not_first f z a b ha hab (mem_filter.mp hz).2
  have hcard := card_le_card hs
  rw [card_image_of_injective _ e.injective, show A =
    (admissible r) ×ˢ (univ : Finset (Remaining a b → Slot)) from rfl, card_product,
    card_univ] at hcard
  have he : Fintype.card (Fin n → Slot) =
      Fintype.card (Fin r → Pair) * Fintype.card (Remaining a b → Slot) :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  calc
    _ ≤ ((admissible r).card : ℝ) * (Fintype.card (Remaining a b → Slot) : ℝ) :=
      by exact_mod_cast hcard
    _ ≤ _ := by
      rw [he,Nat.cast_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (admissible_bound r) (Nat.cast_nonneg _)

/-- Count the same pairs of a word and its slot assignment in the two orders. -/
theorem double_count (n : ℕ) :
    (∑ f : Word (Fin n), ((survives f).card : ℝ)) =
      ((avoidFirst n).card : ℝ) * Fintype.card (Fin n → Slot) := by
  let g := fun f : Word (Fin n) => if ¬ First f.val then (1 : ℝ) else 0
  have fixed (z : Fin n → Slot) :
      (∑ f : Word (Fin n), g (reindex (order z) f)) = ((avoidFirst n).card : ℝ) := by
    calc
      _ = ∑ f : Word (Fin n), g f := Equiv.sum_comp (relabel (order z)) g
      _ = _ := sum_boole (fun f : Word (Fin n) => ¬ First f.val) univ
  calc
    _ = ∑ f : Word (Fin n), ∑ z : Fin n → Slot, g (reindex (order z) f) := by
      refine sum_congr rfl fun f _ => ?_
      exact natCast_card_filter (fun z => ¬ First (reindex (order z) f).val) univ
    _ = _ := by rw [sum_comm]; simp only [fixed, sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem upper_total (n : ℕ) :
    ((avoidFirst n).card : ℝ) ≤ 2 ^ 1058 * total true n := by
  have hc : (0 : ℝ) < Fintype.card (Fin n → Slot) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_right _ hc
  rw [← double_count, total, mul_sum, sum_mul]
  exact sum_le_sum fun f _ => survives_le f

end CayleyAvoid
