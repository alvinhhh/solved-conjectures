import SSIDefs
import FosBeta
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating a quota density against a Shapley value. -/

namespace Fos
open SSI Finset MeasureTheory

noncomputable def tiltQuota {α : Type} [DecidableEq α] [Fintype α]
    (w : α → ℝ) (i : α) (h : ℝ → ℝ) (t : ℝ) :=
  ∑ S ∈ (univ.erase i).powerset, SSI.mass (univ.erase i) (fun _ => t) S *
    (∫ q in W w S..(W w S + w i), h q)

private theorem mass_const {α : Type} [DecidableEq α] (U S : Finset α)
    (h : S ⊆ U) (t : ℝ) :
    SSI.mass U (fun _ => t) S = t^S.card * (1-t)^(U.card-S.card) := by
  have hin : (∏ i ∈ S, if i ∈ S then t else 1-t) = t^S.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [hi]
  have hout : (∏ i ∈ U \ S, if i ∈ S then t else 1-t) = (1-t)^(U.card-S.card) := by
    rw [← card_sdiff_of_subset h, ← prod_const]
    exact prod_congr rfl fun i hi => by simp [(mem_sdiff.mp hi).2]
  unfold SSI.mass
  rw [← prod_sdiff h, hin, hout, mul_comm]

private theorem continuous_mass_const {α : Type} [DecidableEq α] (U S : Finset α)
    (h : S ⊆ U) : Continuous (fun t : ℝ => SSI.mass U (fun _ => t) S) := by
  simp_rw [mass_const U S h]
  fun_prop

theorem continuous_tiltQuota {α : Type} [DecidableEq α] [Fintype α]
    (w : α → ℝ) (i : α) (h : ℝ → ℝ) : Continuous (tiltQuota w i h) := by
  unfold tiltQuota
  refine continuous_finsetSum _ fun S hS => ?_
  exact (continuous_mass_const _ _ (mem_powerset.mp hS)).mul continuous_const

/-- Consecutive rank tails differ by one binomial term. At the last rank
the remaining term is just a power. -/
private theorem binomial_integral (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) * (∫ t in (0:ℝ)..1, t^k * (1-t)^(n-k)) = 1 / ((n:ℝ)+1) := by
  rcases hk.eq_or_lt with heq | hlt
  · subst n
    have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^(k+1)) (((k:ℝ)+1)*x^k) x := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hasDerivAt_pow (k+1) x
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0:ℝ)) (b := 1) (f' := fun x => ((k:ℝ)+1)*x^k)
      (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul] at h
    apply (eq_div_iff (by positivity)).mpr
    simpa [mul_comm] using h
  · have hd (x : ℝ) : rankPoly n (k+1) x =
        rankPoly n k x + (n.choose k : ℝ) * (x^k * (1-x)^(n-k)) := by
      rw [rankPoly, sum_range_succ, rankPoly, mul_assoc]
    have hr : IntervalIntegrable (rankPoly n k) volume 0 1 := by
      apply Continuous.intervalIntegrable
      unfold rankPoly
      refine continuous_finsetSum _ fun j _ => ?_
      fun_prop
    have ht : IntervalIntegrable
        (fun x : ℝ => (n.choose k : ℝ) * (x^k * (1-x)^(n-k))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hm := rankPoly_mean n (k+1) hlt
    simp_rw [hd] at hm
    rw [intervalIntegral.integral_add hr ht, rankPoly_mean n k hk,
      intervalIntegral.integral_const_mul, Nat.cast_succ, add_div] at hm
    exact add_left_cancel hm

private theorem coeff_integral (n k : ℕ) (hk : k ≤ n) :
    (∫ t in (0:ℝ)..1, t^k * (1-t)^(n-k)) = coeff (n+1) k := by
  have hc : (n.choose k : ℝ) * k.factorial * (n-k).factorial = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hp : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply mul_left_cancel₀ hp
  rw [binomial_integral n k hk, coeff, Nat.add_sub_cancel, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, ← mul_div_assoc, ← mul_assoc, hc]
  field_simp

private theorem mass_integral {α : Type} [DecidableEq α] [Fintype α]
    (i : α) (S : Finset α) (hS : S ⊆ univ.erase i) :
    (∫ t in (0:ℝ)..1, SSI.mass (univ.erase i) (fun _ => t) S) =
      coeff (Fintype.card α) S.card := by
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨i⟩
  simp_rw [mass_const _ _ hS]
  rw [coeff_integral _ _ (card_le_card hS), card_erase_of_mem (mem_univ i), card_univ,
    Nat.sub_add_cancel hn]

private theorem weight_insert {α : Type} [DecidableEq α] (w : α → ℝ)
    (i : α) (S : Finset α) (hi : i ∉ S) :
    W w (insert i S) = W w S + w i := by
  unfold W
  rw [sum_insert hi, add_comm]

theorem quota_integral {α : Type} [DecidableEq α] [Fintype α]
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1) (i : α)
    (h : ℝ → ℝ) (hh : Continuous h) :
    (∫ q in (0:ℝ)..1, h q * phi (V false w q) i) =
      ∫ t in (0:ℝ)..1, tiltQuota w i h t := by
  have hi (S : Finset α) (hS : S ∈ (univ.erase i).powerset) : i ∉ S :=
    fun hm => (notMem_erase i univ) (mem_powerset.mp hS hm)
  have he (q : ℝ) : h q * phi (V false w q) i =
      ∑ S ∈ (univ.erase i).powerset, coeff (Fintype.card α) S.card *
        (Set.Ioc (W w S) (W w S + w i)).indicator h q := by
    rw [phi, Finset.mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hwS := weight_insert w i S (hi S hS)
    by_cases hq : q ≤ W w S
    · have hq' := hq.trans (le_add_of_nonneg_right (hw i))
      simp [V, test, hwS, hq, hq', Set.indicator, not_lt.mpr hq]
    · by_cases hq' : q ≤ W w S + w i <;>
        simp [V, test, hwS, hq, hq', Set.indicator, lt_of_not_ge hq, mul_comm]
  have hint (S : Finset α) : IntervalIntegrable
      ((Set.Ioc (W w S) (W w S + w i)).indicator h) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hh.intervalIntegrable 0 1).1.indicator measurableSet_Ioc
  simp_rw [he]
  unfold tiltQuota
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro S _
    exact (hint S).const_mul _
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro S hS
    exact ((continuous_mass_const _ _ (mem_powerset.mp hS)).intervalIntegrable _ _).mul_const _
  refine sum_congr rfl fun S hS => ?_
  have hlo : 0 ≤ W w S := sum_nonneg fun j _ => hw j
  have hhi : W w S + w i ≤ 1 := by
    rw [← weight_insert w i S (hi S hS), ← h1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hw j
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    mass_integral i S (mem_powerset.mp hS), intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right
      (Set.Ioc_subset_Ioc hlo hhi), intervalIntegral.integral_of_le (le_add_of_nonneg_right (hw i))]

end Fos

#print axioms Fos.continuous_tiltQuota
#print axioms Fos.quota_integral
