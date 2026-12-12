import WeightedHeight
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin

namespace BinomialRows.Weighted

open Finset

/-- Count high cells over the r retained blocks. The bound is allowed to
use the full sample of r+1 blocks, including the initial prefix. -/
def HighTail {ι : Type*} [Fintype ι] (r u : ℕ) (h : ℕ → ι → ℕ) : Prop :=
  ∀ t : ℕ, (univ.filter (fun i : Fin r × ι => t < h i.1.val i.2)).card * 2 ^ t ≤
    Fintype.card ι * (r + 1) * 2 ^ u

theorem tail_sum {ι : Type*} [Fintype ι] {r u : ℕ} (hr : 0 < r) (h : ℕ → ι → ℕ)
    (ht : HighTail r u h) :
    (∑ b ∈ range r, ∑ i, h b i) ≤ (u + 3) * (Fintype.card ι * r) := by
  have hh := height_sum (fun x : Fin r × ι => h x.1.val x.2) (u+1) (by
    intro t
    refine (ht t).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, Nat.pow_succ]
    calc
      _ ≤ Fintype.card ι * (r * 2) * 2 ^ u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ac_rfl)
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm r (Fintype.card ι)] at hh
  rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ i, h b i)]
  exact hh

end BinomialRows.Weighted
