import SketchRootLarge
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.IntervalCases

namespace SketchRegion

private def thresholdValue (k : ℕ) (p : ℝ) : ℝ :=
  p ^ (3 * k) * (1 + (k : ℝ) * (1 + p ^ 3))

private def poly (k : ℕ) (p : ℝ) : ℝ :=
  2 * p ^ (2 * k + 1) * (1 + p ^ 3) -
    (1 + p ^ (2 * k + 4)) * (1 - p ^ 3 + 2 * p ^ (3 * k + 3))

private def positivePart (k : ℕ) (p : ℝ) : ℝ :=
  2 * p ^ (2 * k - 1) * (∑ i ∈ Finset.range (k + 2), p ^ i) +
    p ^ (2 * k + 2) * (∑ i ∈ Finset.range (3 * k + 3), p ^ i) +
    p ^ (2 * k + 5) * (∑ i ∈ Finset.range (3 * k), p ^ i)

private theorem factor_poly {k : ℕ} (hk : 2 ≤ k) (p : ℝ) :
    poly k p = (positivePart k p * p ^ 2 - (1 + p + p ^ 2)) * (1 - p) := by
  unfold positivePart
  rw [sub_mul, mul_right_comm _ (p ^ 2) (1 - p),
    add_mul _ _ (1 - p), add_mul _ _ (1 - p),
    mul_assoc _ _ (1 - p), geom_sum_mul_neg,
    mul_assoc _ _ (1 - p), geom_sum_mul_neg,
    mul_assoc _ _ (1 - p), geom_sum_mul_neg]
  unfold poly
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 * (2 + n) - 1 = 3 + 2 * n by omega]
  ring

private theorem positivePart_mono {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) (k : ℕ) :
    positivePart k q ≤ positivePart k p := by
  have hp := hq.trans_le hqp
  have hs (n : ℕ) : (∑ i ∈ Finset.range n, q ^ i) ≤ ∑ i ∈ Finset.range n, p ^ i :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hq.le hqp i
  have hm (a n : ℕ) : q ^ a * (∑ i ∈ Finset.range n, q ^ i) ≤
      p ^ a * (∑ i ∈ Finset.range n, p ^ i) :=
    mul_le_mul (pow_le_pow_left₀ hq.le hqp a) (hs n) (by positivity) (by positivity)
  unfold positivePart
  rw [mul_assoc 2, mul_assoc 2]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hm _ _) (by norm_num))
    (hm _ _)) (hm _ _)

private theorem propagate {k : ℕ} {q p : ℝ} (hk : 2 ≤ k) (hq : 0 < q) (hqp : q ≤ p)
    (hp1 : p < 1) (hbase : 0 ≤ poly k q) : 0 ≤ poly k p := by
  rw [factor_poly hk] at hbase ⊢
  have hq1 := hqp.trans_lt hp1
  have h := sub_nonneg.mp (nonneg_of_mul_nonneg_left hbase (sub_pos.mpr hq1))
  refine mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr hp1.le)
  apply le_of_mul_le_mul_right _ (pow_pos hq 2)
  calc
    _ ≤ (1 + q + q ^ 2) * p ^ 2 := by
      have hp := hq.trans_le hqp
      linarith only [mul_nonneg (sub_nonneg.mpr hqp) (by positivity : 0 ≤ p + q + p * q)]
    _ ≤ positivePart k q * q ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg p)
    _ = positivePart k q * p ^ 2 * q ^ 2 := mul_right_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (positivePart_mono hq hqp k) (sq_nonneg p)) (sq_nonneg q)

private theorem small_base {k : ℕ} (hk : 2 ≤ k) (hk' : k < 10) :
    ∃ q : ℝ, 0 < q ∧ thresholdValue k q < 1 ∧ 0 ≤ poly k q := by
  interval_cases k
  · exact ⟨78 / 100, by norm_num [thresholdValue, poly]⟩
  · exact ⟨82 / 100, by norm_num [thresholdValue, poly]⟩
  · exact ⟨84 / 100, by norm_num [thresholdValue, poly]⟩
  · exact ⟨86 / 100, by norm_num [thresholdValue, poly]⟩
  · exact ⟨87 / 100, by norm_num [thresholdValue, poly]⟩
  · exact ⟨88 / 100, by norm_num [thresholdValue, poly]⟩
  · exact ⟨89 / 100, by norm_num [thresholdValue, poly]⟩
  · exact ⟨90 / 100, by norm_num [thresholdValue, poly]⟩

private theorem find_root {k : ℕ} {p : ℝ} (hk : 10 ≤ k) (hp : 0 < p)
    (hroot : 1 ≤ thresholdValue k p) :
    ∃ q : ℝ, 0 < q ∧ q ≤ p ∧ thresholdValue k q = 1 := by
  have hzero : thresholdValue k 0 = 0 := by
    simp [thresholdValue, zero_pow (show 3 * k ≠ 0 by omega)]
  have hc : Continuous (thresholdValue k) := by
    unfold thresholdValue
    exact (continuous_id.pow _).mul (continuous_const.add
      (continuous_const.mul (continuous_const.add (continuous_id.pow _))))
  obtain ⟨q, ⟨hq, hqp⟩, he⟩ := intermediate_value_Icc hp.le hc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (thresholdValue k 0) (thresholdValue k p) from
      ⟨by rw [hzero]; norm_num, hroot⟩)
  refine ⟨q, lt_of_le_of_ne hq ?_, hqp, he⟩
  rintro rfl
  exact zero_ne_one (hzero.symm.trans he)

theorem polynomial {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp : 0 < p) (hp1 : p < 1)
    (hroot : 1 ≤ p ^ (3 * k) * (1 + (k : ℝ) * (1 + p ^ 3))) :
    0 ≤ 2 * p ^ (2 * k + 1) * (1 + p ^ 3) -
      (1 + p ^ (2 * k + 4)) * (1 - p ^ 3 + 2 * p ^ (3 * k + 3)) := by
  by_cases hlarge : 10 ≤ k
  · obtain ⟨q, hq, hqp, he⟩ := find_root hlarge hp hroot
    exact propagate hk hq hqp hp1 (large_root hlarge hq (hqp.trans_lt hp1) he)
  · obtain ⟨q, hq, hlow, hbase⟩ := small_base hk (lt_of_not_ge hlarge)
    have hqp : q ≤ p := by
      by_contra! h
      have hle : thresholdValue k p ≤ thresholdValue k q :=
        mul_le_mul (pow_le_pow_left₀ hp.le h.le _)
          (add_le_add_right (mul_le_mul_of_nonneg_left
            (add_le_add_right (pow_le_pow_left₀ hp.le h.le 3) 1) (Nat.cast_nonneg k)) 1)
          (by positivity) (by positivity)
      exact (not_lt_of_ge (le_trans hroot hle)) hlow
    exact propagate hk hq hqp hp1 hbase

end SketchRegion
