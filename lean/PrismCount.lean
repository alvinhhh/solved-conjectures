import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PrismCount

/-- The height loss bounds the weighted positive derivatives. -/
theorem positive_derivative_bound
    {ι : Type*} [Fintype ι] {d c : ℕ} (hc : 2 ≤ c)
    (S H H' t : ι → ℝ)
    (hS : ∀ i, 0 ≤ S i) (hH : ∀ i, 1 ≤ H i)
    (hH' : ∀ i, 1 ≤ H' i)
    (hheight : ∀ i, H' i = H i - ((c : ℝ) - 1) * t i)
    (hbudget : ∑ i, S i * (H i - 1) = (d : ℝ) * ((c : ℝ) - 1)) :
    ∑ i, S i * max (t i) 0 ≤ (d : ℝ) := by
  have hcpos : 0 < (c : ℝ) - 1 := by
    have htwo : (2 : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hc
    linarith
  have hpoint : ∀ i, ((c : ℝ) - 1) * max (t i) 0 ≤ H i - 1 := by
    intro i
    rcases le_total (t i) 0 with ht | ht
    · rw [max_eq_right ht, mul_zero]
      linarith [hH i]
    · rw [max_eq_left ht]
      linarith [hH' i, hheight i]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hS i))
  have hfactor :
      (∑ i, S i * (((c : ℝ) - 1) * max (t i) 0)) =
        ((c : ℝ) - 1) * ∑ i, S i * max (t i) 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfactor, hbudget] at hsum
  nlinarith

/-- A sum of d real weights at least one and at most d is minimal termwise. -/
theorem weights_eq_one {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ j, 1 ≤ w j) (hsum : ∑ j, w j ≤ (d : ℝ)) :
    ∀ j, w j = 1 := by
  have hzero : (∑ j, (w j - 1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    simpa using sub_nonpos.mpr hsum
  intro j
  have hsingle : w j - 1 ≤ ∑ k, (w k - 1) :=
    Finset.single_le_sum (fun k _ => sub_nonneg.mpr (hw k)) (Finset.mem_univ j)
  linarith [hw j]

/-- Once the weights are one, barycenter bounds control the outer interval count. -/
theorem interval_count_bound
    {d c : ℕ} (w Louter Uouter : Fin d → ℝ) (L U b : ℝ)
    (hw : ∀ j, w j = 1)
    (hcentral : U - L ≤ (c : ℝ) + 1)
    (hlower : L * (∑ j, w j) ≤ ∑ j, w j * Louter j)
    (hupper : (∑ j, w j * Uouter j) ≤ U * (∑ j, w j))
    (hb : b ≤ 2 + ∑ j, (Uouter j - Louter j + 1)) :
    b ≤ (d : ℝ) * (c : ℝ) + 2 * (d : ℝ) + 2 := by
  simp only [hw, one_mul] at hlower hupper
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hlower hupper
  have hlength := mul_le_mul_of_nonneg_left hcentral (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hb
  nlinarith

/-- The finite-sum conclusion of the prism argument: unit simplex weights and
    the boundary count bound. Endpoint order hypotheses record the interval data. -/
theorem prism_count
    {ι : Type*} [Fintype ι] {d c : ℕ} (_hd : 3 ≤ d) (hc : 2 ≤ c)
    (S H H' t : ι → ℝ) (w Louter Uouter : Fin d → ℝ) (L U b : ℝ)
    (hS : ∀ i, 0 ≤ S i) (hH : ∀ i, 1 ≤ H i)
    (hH' : ∀ i, 1 ≤ H' i)
    (hheight : ∀ i, H' i = H i - ((c : ℝ) - 1) * t i)
    (hbudget : ∑ i, S i * (H i - 1) = (d : ℝ) * ((c : ℝ) - 1))
    (hprojection : (∑ i, S i * max (t i) 0) = ∑ j, w j)
    (hw : ∀ j, 1 ≤ w j)
    (_houter : ∀ j, Louter j ≤ Uouter j) (_hcentralOrder : L ≤ U)
    (hcentral : U - L ≤ (c : ℝ) + 1)
    (hlower : L * (∑ j, w j) ≤ ∑ j, w j * Louter j)
    (hupper : (∑ j, w j * Uouter j) ≤ U * (∑ j, w j))
    (hb : b ≤ 2 + ∑ j, (Uouter j - Louter j + 1)) :
    (∀ j, w j = 1) ∧ b ≤ (d : ℝ) * (c : ℝ) + 2 * (d : ℝ) + 2 := by
  have hsum := positive_derivative_bound hc S H H' t hS hH hH' hheight hbudget
  rw [hprojection] at hsum
  have hone := weights_eq_one w hw hsum
  exact ⟨hone, interval_count_bound w Louter Uouter L U b hone hcentral hlower hupper hb⟩

end PrismCount

#print axioms PrismCount.positive_derivative_bound
#print axioms PrismCount.weights_eq_one
#print axioms PrismCount.interval_count_bound
#print axioms PrismCount.prism_count
