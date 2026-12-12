import PlaneBinomial

/-! Transfer a truncated approximation to the full binomial transform. -/

namespace SteinerTime
open Finset

private theorem binEval_bound (d k : ℕ) (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ h, h ≤ d → |c h| ≤ M) : |binEval d c k| ≤ M * 2^k := by
  have hsum : (∑ h ∈ range (d+1), (k.choose h : ℝ)) ≤ 2^k := by
    have hall : (∑ h ∈ range (k+1), (k.choose h : ℝ)) = 2^k := by
      exact_mod_cast Nat.sum_range_choose k
    rw [← hall]
    rcases le_total d k with h | h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
        fun _ _ _ => by positivity
    · refine le_of_eq (sum_subset (range_mono (Nat.succ_le_succ h)) ?_).symm
      intro j _ hj
      have hj' : k < j := Nat.le_of_not_lt (mt mem_range.mpr hj)
      rw [Nat.choose_eq_zero_of_lt hj', Nat.cast_zero]
  unfold binEval
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hsum hM))
  rw [mul_sum]
  refine sum_le_sum fun h hh => ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (k.choose h) : (0 : ℝ) ≤ _)]
  exact mul_le_mul_of_nonneg_right (hc h (Nat.le_of_lt_succ (mem_range.mp hh))) (by positivity)

private theorem weight_sum_bound (n : ℕ) (s : Finset ℕ) (hs : s ⊆ range (n+1))
    (y : ℝ) (hy : 0 ≤ y) :
    (∑ k ∈ s, (n.choose k : ℝ) * y^k) ≤ Real.exp ((n:ℝ)*y) := by
  calc
    _ ≤ ∑ k ∈ range (n+1), (n.choose k : ℝ) * y^k :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = (y+1)^n := by
      rw [add_pow]
      exact sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm]
    _ ≤ Real.exp ((n:ℝ)*y) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp y) n

private theorem signed_sum_bound (n : ℕ) (s : Finset ℕ) (g : ℕ → ℝ)
    (x a B : ℝ) (hx : 0 ≤ x) (hg : ∀ k ∈ s, |g k| ≤ B * a^k) :
    |∑ k ∈ s, (n.choose k : ℝ) * (-x)^k * g k| ≤
      B * ∑ k ∈ s, (n.choose k : ℝ) * (a*x)^k := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx,
    abs_of_nonneg (Nat.cast_nonneg (n.choose k) : (0 : ℝ) ≤ _)]
  refine (mul_le_mul_of_nonneg_left (hg k hk) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

/-- On the omitted levels, replacing the factor 2^K by 2^k enlarges every term. -/
private theorem tail_weight_bound (n K : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ k ∈ range (n+1) \ range (K+1), (n.choose k : ℝ) * (2*x)^k) ≤
      Real.exp (4*(n:ℝ)*x - (K:ℝ)*Real.log 2) := by
  rw [Real.exp_sub, Real.exp_nat_mul (Real.log 2), Real.exp_log (by positivity),
    le_div_iff₀ (by positivity), sum_mul, show 4*(n:ℝ)*x = (n:ℝ)*(4*x) by ring]
  refine le_trans ?_ (weight_sum_bound n (range (n+1) \ range (K+1)) sdiff_subset
    (4*x) (by positivity))
  refine sum_le_sum fun k hk => ?_
  have hK : K ≤ k := le_of_lt (Nat.le_of_not_lt (mt mem_range.mpr (mem_sdiff.mp hk).2) :
    K + 1 ≤ k)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hK)
    (by positivity)).trans_eq ?_
  rw [mul_assoc, ← mul_pow, show 2*x*2 = 4*x by ring]

theorem transfer_bound (n K d : ℕ) (c f : ℕ → ℝ) (t v M E : ℝ)
    (hKn : K < n) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hc : ∀ h, h ≤ d → |c h| ≤ M)
    (hQ : ∀ k, k ≤ K → |f k - binEval d c k| ≤ E)
    (hv : |v - ∑ k ∈ range (K+1), (n.choose k : ℝ) * (-Real.exp (-t))^k * f k| ≤
      3 * (n.choose (K+1) : ℝ) * Real.exp (-t)^(K+1)) :
    |v - ∑ h ∈ range (d+1), c h * (-1:ℝ)^h * kernel n h t| ≤
      E * Real.exp ((n:ℝ)*Real.exp (-t)) +
        (M+3)*Real.exp (4*(n:ℝ)*Real.exp (-t) - (K:ℝ)*Real.log 2) := by
  let x := Real.exp (-t)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  let low := range (K+1)
  let high := range (n+1) \ low
  let w (k : ℕ) := (n.choose k : ℝ) * (-x)^k
  let R := Real.exp (4*(n:ℝ)*x - (K:ℝ)*Real.log 2)
  have hsub : low ⊆ range (n+1) := range_mono (Nat.succ_le_succ hKn.le)
  have htail : (∑ k ∈ high, (n.choose k : ℝ) * (2*x)^k) ≤ R :=
    tail_weight_bound n K x hx
  have hnext : |v - ∑ k ∈ low, w k * f k| ≤ 3 * R := by
    refine hv.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hmem : K+1 ∈ high := mem_sdiff.mpr
      ⟨mem_range.mpr (Nat.succ_lt_succ hKn), by simp [low]⟩
    refine le_trans ?_ ((single_le_sum (f := fun k => (n.choose k : ℝ) * (2*x)^k)
      (fun _ _ => by positivity) hmem).trans htail)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith only [hx]) _)
      (by positivity)
  have hlow : |(∑ k ∈ low, w k * f k) - ∑ k ∈ low, w k * binEval d c k| ≤
      E * Real.exp ((n:ℝ)*x) := by
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
    have h := signed_sum_bound n low (fun k => f k - binEval d c k) x 1 E hx
      (fun k hk => by
        rw [one_pow, mul_one]
        exact hQ k (Nat.le_of_lt_succ (mem_range.mp hk)))
    rw [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (weight_sum_bound n low hsub x hx) hE)
  have hhigh : |∑ k ∈ high, w k * binEval d c k| ≤ M * R :=
    (signed_sum_bound n high (binEval d c) x 2 M hx
      (fun k _ => binEval_bound d k c M hM hc)).trans (mul_le_mul_of_nonneg_left htail hM)
  rw [← kernel_binEval]
  change |v - ∑ k ∈ range (n+1), w k * binEval d c k| ≤
    E * Real.exp ((n:ℝ)*x) + (M+3)*R
  rw [← sum_sdiff hsub]
  refine (abs_sub_le v (∑ k ∈ low, w k * f k) _).trans ?_
  refine (add_le_add hnext (abs_sub_le _ (∑ k ∈ low, w k * binEval d c k) _)).trans ?_
  rw [add_comm (∑ k ∈ high, w k * binEval d c k), sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg]
  exact (add_le_add le_rfl (add_le_add hlow hhigh)).trans_eq (by ring)

end SteinerTime

#print axioms SteinerTime.transfer_bound
