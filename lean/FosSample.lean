import FosGame
import SSIBridge

/-! Normalization and rank selection for samples in the unit cube. -/

namespace Fos
open SSI Finset
noncomputable section

private theorem raw_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ raw x ∧ raw x ≤ 2 := by
  unfold raw eps
  constructor <;> linarith only [hx.1, hx.2]

private theorem total_lower {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    (n : ℝ) ≤ ∑ i, raw (y i) := by
  calc
    _ = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => (raw_bounds (hy i)).1

private theorem total_average {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    (∑ i, raw (y i)) = (n : ℝ) * raw (average y) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold raw average
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem sample_weights {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i, 0 ≤ weights y i) ∧ W (weights y) univ = 1 ∧
    (∀ i, (n : ℝ) * weights y i ≤ 2) ∧ 1/(n : ℝ) ≤ ∑ i, (weights y i)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht := total_lower y hy
  have hp := hn'.trans_le ht
  have hsum : (∑ i, weights y i) = 1 := by
    unfold weights
    rw [← sum_div, div_self hp.ne']
  refine ⟨fun i => div_nonneg (zero_le_one.trans (raw_bounds (hy i)).1) hp.le, hsum, ?_, ?_⟩
  · intro i
    rw [weights, ← mul_div_assoc, div_le_iff₀ hp, mul_comm (2 : ℝ)]
    exact mul_le_mul ht (raw_bounds (hy i)).2 (zero_le_one.trans (raw_bounds (hy i)).1) hp.le
  · rw [div_le_iff₀ hn']
    have h := sum_mul_sq_le_sq_mul_sq univ (weights y) (fun _ => 1)
    simpa only [mul_one, hsum, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h

theorem sample_rank {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (hi : Function.Injective y)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ i, ranked y k i ∧ weights y i = raw (rankValue y k) / ((n : ℝ) * raw (average y)) ∧
      (∀ q, pivot k y q = phi (V false (weights y) q) i) := by
  obtain ⟨i,hr,hu⟩ := unique_rank y hi k hk hkn
  refine ⟨i, hr, ?_, ?_⟩
  · have ht := (show 0 < (n : ℝ) by exact_mod_cast hn).trans_le (total_lower y hy)
    rw [rank_value y hi k i hr, ← total_average hn y, eq_div_iff ht.ne', weights,
      div_mul_cancel₀ _ ht.ne']
  · intro q
    rw [pivot, sum_eq_single_of_mem i (mem_univ _), ite_eq_left hr]
    intro j _ hne
    exact ite_eq_right (fun hj => hne (hu j hj))

private theorem ranked_map {n : ℕ} {y z : Fin n → ℝ} {k : ℕ} {i : Fin n}
    (hr : ranked y k i) (h : ∀ j, z j < z i ↔ y j < y i) : ranked z k i := by
  unfold ranked at hr ⊢
  simpa only [h] using hr

theorem sample_order {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (hi : Function.Injective y)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ i, ranked (fun j => raw (y j)) k i ∧ ranked (weights y) k i ∧
      ∀ q, pivot k y q = (GLT.orderMean i (fun S =>
        if W (weights y) S < q ∧ q ≤ W (weights y) S + weights y i then 1 else 0) : ℝ) := by
  obtain ⟨i,hr,_,hp⟩ := sample_rank hn y hy hi k hk hkn
  have he : 0 < eps := by unfold eps; norm_num
  have ht := (show 0 < (n : ℝ) by exact_mod_cast hn).trans_le (total_lower y hy)
  have hm (j : Fin n) : raw (y j) < raw (y i) ↔ y j < y i := by
    rw [raw, raw, add_lt_add_iff_left, mul_lt_mul_iff_right₀ he]
  refine ⟨i, ranked_map hr hm, ranked_map hr ?_, ?_⟩
  · intro j
    rw [weights, weights, div_lt_div_iff_of_pos_right ht, hm]
  · intro q
    exact (hp q).trans (order_bridge _ (sample_weights hn y hy).1 q i)

end
end Fos

#print axioms Fos.sample_weights
#print axioms Fos.sample_rank
#print axioms Fos.sample_order
