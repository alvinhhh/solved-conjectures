import SpectralExtGrowth

/-!
# Numerical comparisons for the two objectives

The bounds below use scalar Rayleigh estimates. The existence of the trial
functions and the interpretation of their energies and variances are external
hypotheses.
-/

namespace ExtremalPair

/-- If an edge is added between vertices with equal value `z` distinct from
the old center `c`, the energy is unchanged and the variance strictly increases.
Here `w` is the old total weight and `d` is the new center. -/
theorem twin_decrease
    {x y Q V w z c d : ℝ} (hx : 0 < x) (hQ : 0 < Q) (hw : 0 < w)
    (hz : z ≠ c) (hv : Q + w * (d - c) ^ 2 + 2 * (z - d) ^ 2 ≤ V)
    (hr : y * V ≤ x * Q) : y < x := by
  have hQV : Q < V := by
    rcases eq_or_ne d c with rfl | h
    · have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hz)
      linarith
    · have hp := mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
      linarith [sq_nonneg (z - d)]
  exact lt_of_mul_lt_mul_right (hr.trans_lt (mul_lt_mul_of_pos_left hQV hx)) (hQ.trans hQV).le

/-- Deleting an edge cannot increase the trial energy. If it costs at most
two variance units, the displayed scale condition suffices for a loss of `δ`. -/
theorem deletion_cost
    {x y Q V δ : ℝ} (hx : 0 ≤ x) (hQ : 2 < Q) (hδ : 0 ≤ δ)
    (hv : Q - 2 ≤ V) (hr : y * V ≤ x * Q) (hscale : 2 * x ≤ δ * (Q - 2)) :
    y ≤ x + δ := by
  apply le_of_mul_le_mul_right _ (show 0 < V by linarith)
  calc
    _ ≤ x * Q := hr
    _ ≤ (x + δ) * (Q - 2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (add_nonneg hx hδ)

/-- Both single-edge competitors are admissible. One strictly reduces the
second value and the other strictly reduces the first. -/
theorem maximum_balance
    {x y u v p q b r δ η : ℝ}
    (hdel : max x y ≤ max u v) (hadd : max x y ≤ max p q)
    (hu : u ≤ x + δ) (hv : v < y) (hp : p < x) (hq : q ≤ y + δ)
    (hx : |x - r| ≤ η) (hy : |y - b| ≤ η) :
    |b - r| ≤ δ + 2 * η := by
  have h1 : y ≤ u := by
    by_contra! h
    exact (not_lt_of_ge ((le_max_right x y).trans hdel)) (max_lt h hv)
  have h2 : x ≤ q := by
    by_contra! h
    exact (not_lt_of_ge ((le_max_left x y).trans hadd)) (max_lt hp h)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

/-- The lower bound on the rooted eigenvalue and an upper bound from the
leading constant 54 force the cubic estimate in the counting theorem. -/
theorem cubic_estimate
    {m l r A : ℝ} (hm : 1 ≤ m) (hl : 0 ≤ l) (hlm : l ≤ m) (hA : 0 ≤ A)
    (hroot : 1 ≤ (l + 1) * ((m - l) ^ 2 + m) * r)
    (hupper : (2 * m) ^ 3 * r ≤ 54 * (1 + A / m)) :
    4 * m ^ 3 ≤ 27 * l * (m - l) ^ 2 + 27 * (3 + 4 * A) * m ^ 2 := by
  have hm0 : 0 < m := by linarith
  let P := (l + 1) * ((m - l) ^ 2 + m)
  have hP : 0 ≤ P := by unfold P; positivity
  have hk : (m - l) ^ 2 ≤ m ^ 2 :=
    (sq_le_sq₀ (by linarith) hm0.le).mpr (by linarith)
  have hP1 : P ≤ l * (m - l) ^ 2 + 3 * m ^ 2 := by
    unfold P
    nlinarith [mul_le_mul_of_nonneg_right hlm hm0.le]
  have hP2 : P ≤ 4 * m ^ 3 := by
    have hterm := mul_le_mul hlm hk (sq_nonneg _) hm0.le
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg m)]
  have hfrac : P * (A / m) ≤ 4 * A * m ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_right hP2 hA]
  change 1 ≤ P * r at hroot
  linarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ (2 * m) ^ 3 by positivity),
    mul_le_mul_of_nonneg_left hupper hP]

/-- Combine the two edge comparisons with a benchmark `z` for the maximum.
The tolerance `η` covers both the rooted and complementary approximations.
The conclusions are the two numerical inputs to `maximum_count`. -/
theorem maximum_estimates
    {x y u v p q z n m l r A δ η : ℝ}
    (hn : 0 < n) (hm : 1 ≤ m) (hl : 0 ≤ l) (hlm : l ≤ m) (hA : 0 ≤ A)
    (hdel : max x y ≤ max u v) (hadd : max x y ≤ max p q)
    (hu : u ≤ x + δ) (hv : v < y) (hp : p < x) (hq : q ≤ y + δ)
    (hx : |x - r| ≤ η) (hy : |y - 2 * m / n| ≤ η)
    (hroot : 1 ≤ (l + 1) * ((m - l) ^ 2 + m) * r)
    (hz : max x y ≤ z) (hbench : n ^ 3 * (z + η) ^ 4 ≤ 54 * (1 + A / m)) :
    |2 * m / n - r| ≤ δ + 2 * η ∧
    4 * m ^ 3 ≤ 27 * l * (m - l) ^ 2 + 27 * (3 + 4 * A) * m ^ 2 := by
  refine ⟨maximum_balance hdel hadd hu hv hp hq hx hy, cubic_estimate hm hl hlm hA hroot ?_⟩
  have hr : r ≤ z + η := by linarith [(abs_le.mp hx).1, (le_max_left x y).trans hz]
  have hb : 2 * m / n ≤ z + η := by
    linarith [(abs_le.mp hy).1, (le_max_right x y).trans hz]
  have hmul := (div_le_iff₀ hn).mp hb
  have hm0 : 0 ≤ 2 * m := by linarith
  have hz0 : 0 ≤ z + η := (div_nonneg hm0 hn.le).trans hb
  calc
    _ ≤ (2 * m) ^ 3 * (z + η) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ ((z + η) * n) ^ 3 * (z + η) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0 hmul 3) hz0
    _ = n ^ 3 * (z + η) ^ 4 := by ring
    _ ≤ _ := hbench

/-- Comparing a winning sum with a feasible competing sum only requires
one-sided estimates on their respective two terms. -/
theorem sum_comparison
    {x y u v g h b d η : ℝ}
    (hwin : x + y ≤ u + v) (hx : g - η ≤ x) (hy : b - η ≤ y)
    (hu : u ≤ h + η) (hv : v ≤ d + η) :
    g + b ≤ h + d + 4 * η := by
  linarith

end ExtremalPair

#print axioms ExtremalPair.twin_decrease
#print axioms ExtremalPair.deletion_cost
#print axioms ExtremalPair.maximum_balance
#print axioms ExtremalPair.cubic_estimate
#print axioms ExtremalPair.maximum_estimates
#print axioms ExtremalPair.sum_comparison
