import PlaneWords
import PlanePositive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Initial value, derivative, and exponential bound for the remaining time. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

private def remCoeff (D : Family α) (p : ℝ) (E : Finset α) : ℝ :=
  if E.Nonempty then (-1 : ℝ)^(E.card+1) / (hit D E / p) else 0

omit [Fintype α] in
private theorem sum_remCoeff (D : Family α) (p : ℝ) (M : Finset α) :
    ∑ E ∈ M.powerset, remCoeff D p E = p * exactTime D M := by
  unfold remCoeff exactTime
  rw [← sum_filter, mul_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [div_div_eq_mul_div, mul_comm _ p, mul_div_assoc]

private theorem remTime_sum (D : Family α) (p t : ℝ) :
    remTime D p t = ∑ E ∈ (univ : Finset α).powerset, remCoeff D p E * damp D p t E := by
  simp only [remCoeff, ite_mul, zero_mul, ← sum_filter, remTime]

private theorem remTime_bounds (D : Family α) (p : ℝ) (hf : fair D p) (t : ℝ) (ht : 0 ≤ t) :
    remTime D p t ∈ Set.Icc 0 (sizeR α * Real.exp (-t)) := by
  rw [remTime_sum]
  constructor
  · apply damp_pos_sum D p t hf.2.1 ht
    intro M
    rw [sum_remCoeff]
    exact mul_nonneg hf.2.1.le (exact_bounds D p hf M).1
  · let d := fun E : Finset α => if E.card = 1 then (1 : ℝ) else 0
    have h (M : Finset α) : ∑ E ∈ M.powerset, remCoeff D p E ≤ ∑ E ∈ M.powerset, d E := by
      simp only [sum_remCoeff, d, ← sum_filter, ← powersetCard_eq_filter, sum_const,
        card_powersetCard, Nat.choose_one_right, nsmul_eq_mul, mul_one]
      exact (mul_le_mul_of_nonneg_left (exact_bounds D p hf M).2 hf.2.1.le).trans_eq
        (mul_div_cancel₀ _ hf.2.1.ne')
    refine (damp_sum_le D p t hf.2.1 ht (remCoeff D p) d h univ).trans_eq ?_
    simp only [d, ite_mul, one_mul, zero_mul, ← sum_filter, ← powersetCard_eq_filter,
      powersetCard_one, sum_map, Function.Embedding.coeFn_mk, damp, hf.2.2,
      div_self hf.2.1.ne', mul_one, sum_const, nsmul_eq_mul, card_univ, sizeR]

omit [Fintype α] in
private theorem rate_ne_zero (D : Family α) (p : ℝ) (hf : fair D p)
    (E : Finset α) (hE : E.Nonempty) : hit D E / p ≠ 0 := by
  obtain ⟨x, hx⟩ := hE
  have h : hit D {x} ≤ hit D E := by
    unfold hit hits
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro L hL
    obtain ⟨hL, hn⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨hL, fun hd => hn (hd.mono_right (singleton_subset_iff.mpr hx))⟩
  rw [hf.2.2] at h
  exact (div_pos (hf.2.1.trans_le h) hf.2.1).ne'

private theorem deriv_term (k : ℕ) (r t : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => (-1 : ℝ)^(k+1) / r * Real.exp (-s * r))
      ((-1 : ℝ)^k * Real.exp (-t * r)) t := by
  have hl : HasDerivAt (fun s : ℝ => -s * r) (-r) t := by
    rw [← neg_one_mul r]
    exact (hasDerivAt_id' t).neg.mul_const r
  have he : (-1 : ℝ)^(k+1) / r * (Real.exp (-t * r) * -r) =
      (-1 : ℝ)^k * Real.exp (-t * r) := by
    rw [pow_succ, mul_neg_one, neg_div, mul_neg, neg_mul_neg, mul_comm (Real.exp _) r,
      ← mul_assoc, div_mul_cancel₀ _ hr]
  rw [← he]
  exact hl.exp.const_mul _

private theorem remTime_deriv (D : Family α) (p : ℝ) (hf : fair D p) (t : ℝ) :
    HasDerivAt (remTime D p) (comp D p t - 1) t := by
  have hsum : comp D p t - 1 = ∑ E ∈ (univ : Finset α).powerset with E.Nonempty,
      (-1 : ℝ)^E.card * damp D p t E := by
    have h0 : (∅ : Finset α) ∈ (univ : Finset α).powerset := mem_powerset.mpr (empty_subset _)
    have he : (-1 : ℝ)^(∅ : Finset α).card * damp D p t ∅ = 1 := by
      simp [damp, hit, hits]
    rw [comp, ← sum_erase_add _ _ h0, he, add_sub_cancel_right]
    have hfilt : (univ : Finset α).powerset.filter (·.Nonempty) =
        (univ : Finset α).powerset.erase ∅ := by
      ext E
      simp only [mem_filter, mem_erase, nonempty_iff_ne_empty, and_comm]
    rw [hfilt]
  rw [hsum]
  refine HasDerivAt.fun_sum
    (A := fun E : Finset α => fun s => (-1 : ℝ)^(E.card+1) / (hit D E / p) * damp D p s E)
    (A' := fun E => (-1 : ℝ)^E.card * damp D p t E) (fun E hE => ?_)
  exact deriv_term E.card (hit D E / p) t (rate_ne_zero D p hf E (mem_filter.mp hE).2)

theorem remTime_spec (D : Family α) (p : ℝ) (hf : fair D p) :
    remTime D p 0 = p * mean D ∧
    (∀ t : ℝ, HasDerivAt (remTime D p) (comp D p t - 1) t) ∧
    (∀ t : ℝ, 0 ≤ t → remTime D p t ∈ Set.Icc 0 (sizeR α * Real.exp (-t))) := by
  refine ⟨?_, remTime_deriv D p hf, remTime_bounds D p hf⟩
  rw [remTime_sum, mean, (tail_hasSum D p hf univ).tsum_eq]
  simp only [damp, neg_zero, zero_mul, Real.exp_zero, mul_one, sum_remCoeff]

end
end SteinerTime

#print axioms SteinerTime.remTime_spec
