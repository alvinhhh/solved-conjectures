import PlaneBase
import PlanePositive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Regroup the signed coverage sum by the cardinality of the tested set. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

def sliceExp (Y : Finset α → ℝ) (a : ℝ) (k : ℕ) :=
  avg k (fun E => Real.exp (a * Y E))

private theorem damp_slice (D : Family α) (p r t : ℝ) (Y : Finset α → ℝ)
    (hr : 0 < r) (hY : ∀ E, hit D E / p = (E.card : ℝ) - Y E / r)
    (k : ℕ) (hk : k ≤ Fintype.card α) :
    ∑ E ∈ full α k, damp D p t E =
      ((Fintype.card α).choose k : ℝ) * Real.exp (-t)^k * sliceExp Y (t/r) k := by
  have hc : 0 < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have he (E : Finset α) (hE : E ∈ full α k) :
      damp D p t E = Real.exp (-t)^k * Real.exp (t/r * Y E) := by
    rw [damp, hY, (mem_powersetCard.mp hE).2, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [sum_congr rfl he, ← mul_sum, sliceExp, avg, mul_comm (_ : ℝ) (Real.exp (-t)^k),
    mul_assoc, mul_div_cancel₀ _ hc.ne']

private theorem group_slice (D : Family α) (p t : ℝ) (K : ℕ) :
    (∑ E ∈ (univ : Finset α).powerset with E.card ≤ K,
      (-1 : ℝ)^E.card * damp D p t E) =
      ∑ k ∈ range (K+1), (-1 : ℝ)^k * ∑ E ∈ full α k, damp D p t E := by
  have he := sum_fiberwise_eq_sum_filter (univ : Finset α).powerset (range (K+1))
    Finset.card (fun E => (-1 : ℝ)^E.card * damp D p t E)
  simp only [mem_range, Nat.lt_succ_iff] at he
  rw [← he]
  refine sum_congr rfl fun k _ => ?_
  rw [← powersetCard_eq_filter, mul_sum]
  refine sum_congr rfl fun E hE => ?_
  rw [(mem_powersetCard.mp hE).2]

theorem grouped (D : Family α) (p r t : ℝ) (Y : Finset α → ℝ) (K : ℕ)
    (hp : 0 < p) (hr : 0 < r) (ht : 0 ≤ t) (hK : K < Fintype.card α)
    (hY : ∀ E, hit D E / p = (E.card : ℝ) - Y E / r)
    (hf : sliceExp Y (t/r) (K+1) ≤ 3) :
    |comp D p t - ∑ k ∈ range (K+1), ((Fintype.card α).choose k : ℝ) *
        (-Real.exp (-t))^k * sliceExp Y (t/r) k| ≤
      3 * ((Fintype.card α).choose (K+1) : ℝ) * Real.exp (-t)^(K+1) := by
  have h := bonferroni D p t hp ht K
  rw [group_slice, damp_slice D p r t Y hr hY (K+1) hK] at h
  have hs (k : ℕ) (hk : k ∈ range (K+1)) :
      (-1 : ℝ)^k * (∑ E ∈ full α k, damp D p t E) =
        ((Fintype.card α).choose k : ℝ) * (-Real.exp (-t))^k * sliceExp Y (t/r) k := by
    have hkle := mem_range.mp hk
    rw [damp_slice D p r t Y hr hY k (by omega), ← neg_one_mul (Real.exp (-t)), mul_pow]
    ring
  rw [sum_congr rfl hs] at h
  refine h.trans ?_
  rw [mul_assoc (3 : ℝ), mul_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

end
end SteinerTime

#print axioms SteinerTime.grouped
