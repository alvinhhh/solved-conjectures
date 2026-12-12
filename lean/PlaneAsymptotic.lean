import PlaneIncidence

/-! Uniform consequences of the signed gap estimate. -/

namespace SteinerTime
open Finset Filter Real
open scoped Topology
noncomputable section
universe u

def GapEstimate : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 2 ≤ R ∧
    ∀ (β : Type u) [Fintype β] [DecidableEq β] (D : Family β) (s : ℕ),
    Steiner D s → R ≤ rep β s →
    |scaledGap D s - tau β s / (6 * (rep β s)^2) * center (Fintype.card β)|
      ≤ C * (Real.log (rep β s))^4 / (rep β s)^4

private theorem harmonic_bounds (n : ℕ) :
    log ((n : ℝ) + 1) ≤ harmR n 1 ∧ harmR n 1 ≤ 1 + log n ∧
    0 ≤ harmR n 2 ∧ harmR n 2 ≤ harmR n 1 := by
  induction n with
  | zero => simp [harmR]
  | succ n ih =>
    have h1 : 0 < (n : ℝ) + 1 := by positivity
    have h2 : 0 < (n : ℝ) + 1 + 1 := by positivity
    have hl := log_le_sub_one_of_pos (div_pos h2 h1)
    rw [log_div h2.ne' h1.ne', show ((n : ℝ) + 1 + 1) / (n + 1) - 1 = 1 / (n + 1)
      by field_simp; ring] at hl
    have hu : harmR n 1 + 1 / ((n : ℝ) + 1) ≤ 1 + log ((n : ℝ) + 1) := by
      by_cases hn : n = 0
      · simp [hn, harmR]
      have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have ht := log_le_sub_one_of_pos (div_pos hn' h1)
      rw [log_div hn'.ne' h1.ne', show (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1))
        by field_simp; ring] at ht
      linarith only [ih.2.1, ht]
    have hs : 1 / ((n : ℝ) + 1)^2 ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le h1 (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have step (j : ℕ) : harmR (n+1) j = harmR n j + 1 / ((n : ℝ) + 1)^j :=
      sum_range_succ _ _
    rw [step 1, step 2, pow_one, Nat.cast_succ]
    exact ⟨by linarith only [hl, ih.1], hu, add_nonneg ih.2.2.1 (by positivity),
      add_le_add ih.2.2.2 hs⟩

private theorem center_bounds (n : ℕ) (hl : 1 ≤ log n) :
    |center n - (log n)^2| ≤ 6 * log n := by
  have hn : (0 : ℝ) < n := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    rw [hz, log_zero] at hl
    norm_num at hl
  obtain ⟨ha, hb, hc, hd⟩ := harmonic_bounds n
  have he := (log_le_log hn (show (n : ℝ) ≤ n + 1 by linarith)).trans ha
  have hf : 0 ≤ log n := by linarith only [hl]
  unfold center
  apply abs_le.mpr
  constructor
  · linarith only [hl, hb, hc, pow_le_pow_left₀ hf he 2]
  · linarith only [hl, he, hd, pow_le_pow_left₀ (hf.trans he) hb 2]

private theorem error_threshold (C : ℝ) :
    ∃ T : ℝ, ∀ r : ℝ, T ≤ r → C * (log r)^4 / r ≤ 1 / 12 := by
  have ht : Tendsto (fun r : ℝ => C * (log r)^4 / r) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, mul_zero, ← mul_div_assoc] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).const_mul C
  exact eventually_atTop.1 (ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12)))

private theorem ratio_error (r t a c C : ℝ) (hr : 0 < r) (ht : 1 / (2*r) ≤ t)
    (hC : C * (log r)^4 / r ≤ 1 / 12)
    (ha : |a - t / (6*r^2) * c| ≤ C * (log r)^4 / r^4) :
    |6*r^2 * a / t - c| ≤ 1 := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [show 6*r^2 * a / t - c = 6*r^2 * (a - t / (6*r^2) * c) / t by field_simp,
    abs_div, abs_of_pos ht', div_le_iff₀ ht', one_mul, abs_mul,
    abs_of_pos (show 0 < 6*r^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans (le_trans ?_ ht)
  calc
    _ = (6 / r) * (C * (log r)^4 / r) := by field_simp
    _ ≤ (6 / r) * (1 / 12) := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by field_simp; ring

private theorem ratio_close (x c l ε : ℝ) (hl : 1 ≤ l) (he : 7 < ε * l)
    (hx : |x - c| ≤ 1) (hc : |c - l^2| ≤ 6 * l) : |x / l^2 - 1| < ε := by
  have hp : 0 < l := by linarith
  rw [div_sub_one (by positivity : l^2 ≠ 0), abs_div, abs_of_pos (by positivity : 0 < l^2),
    div_lt_iff₀ (by positivity : 0 < l^2)]
  calc
    |x - l^2| ≤ |x - c| + |c - l^2| := abs_sub_le _ _ _
    _ ≤ 1 + 6 * l := add_le_add hx hc
    _ < _ := by linarith only [hl, mul_lt_mul_of_pos_right he hp]

theorem ratio_uniform_of_estimate (g : GapEstimate.{u}) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (β : Type u) [Fintype β] [DecidableEq β] (D : Family β) (s : ℕ),
      Steiner D s → N ≤ Fintype.card β → |ratio D s - 1| < ε := by
  obtain ⟨C, R, _, _, hg⟩ := g
  obtain ⟨T, hT⟩ := error_threshold C
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((max T R)^2) (exp (max 1 (7 / ε))))
  refine ⟨N, fun β _ _ D s hd hn => ?_⟩
  have hsize : (N : ℝ) ≤ sizeR β := by unfold sizeR; exact_mod_cast hn
  obtain ⟨ha, hb⟩ := max_lt_iff.mp (hN.trans_le hsize)
  have hr := rep_pos D s hd
  have htr : max T R ≤ rep β s := by
    by_contra! h
    exact (ha.trans_le (size_bounds D s hd).2).not_ge (pow_le_pow_left₀ hr.le h.le 2)
  have hp := (exp_pos _).trans hb
  obtain ⟨hl, he⟩ := max_lt_iff.mp ((lt_log_iff_exp_lt hp).mpr hb)
  have hest := ratio_error _ _ _ _ _ hr (tau_bounds D s hd).1
    (hT _ (le_max_left _ _ |>.trans htr)) (hg β D s hd (le_max_right _ _ |>.trans htr))
  rw [ratio, ← div_div]
  exact ratio_close _ _ _ _ hl.le ((div_lt_iff₀' hε).mp he) hest
    (center_bounds (Fintype.card β) hl.le)

theorem eventually_slower_of_estimate (g : GapEstimate.{u}) :
    ∃ N : ℕ, ∀ (β : Type u) [Fintype β] [DecidableEq β] (D : Family β) (s : ℕ),
      Steiner D s → N ≤ Fintype.card β → mean (full β s) < mean D := by
  obtain ⟨N, hN⟩ := ratio_uniform_of_estimate g 1 zero_lt_one
  refine ⟨N, fun β _ _ D s hd hn => ?_⟩
  have hx : 0 < ratio D s := by linarith only [(abs_lt.mp (hN β D s hd hn)).1]
  have hr := rep_pos D s hd
  have ht : 0 < tau β s := lt_of_lt_of_le (by positivity) (tau_bounds D s hd).1
  have hp := prob_pos D s hd
  by_contra! h
  have hg : scaledGap D s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)
  exact hx.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg) (by positivity))

private theorem plane_factor (q k n : ℝ) (hq : 2 < q) (hk : q ≤ k) (hn : k < n) :
    let f := q^2 / (q+1)^2 * (((k-2) / (n-2)) / (k/n))
    0 ≤ f ∧ f ≤ 1 ∧ 1 - f ≤ 4/q := by
  have hq' : 0 < q := by linarith
  have hk' : 0 < k := by linarith
  have hn' : 0 < n := by linarith
  have hm : 0 < n-2 := by linarith
  have hs : 0 < k-2 := by linarith
  let a := q^2 / (q+1)^2
  let b := ((k-2) / (n-2)) / (k/n)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have ha' : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity : 0 < (q+1)^2)]
    linarith only [hq]
  have hb' : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by positivity : 0 < k/n), one_mul, div_le_div_iff₀ hm hn']
    linarith only [hn]
  have ea : 1 - a ≤ 2 / q := by
    unfold a
    field_simp
    linarith only [hq]
  have eb : 1 - b ≤ 2 / q := by
    have h : (k-2) / k ≤ b := by
      unfold b
      rw [le_div_iff₀ (by positivity : 0 < k/n), div_mul_div_cancel₀ hk'.ne']
      exact div_le_div_of_nonneg_left hs.le hm (by linarith)
    calc
      1 - b ≤ 1 - (k-2) / k := sub_le_sub_left h _
      _ = 2/k := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hq' hk
  change 0 ≤ a * b ∧ a * b ≤ 1 ∧ 1 - a * b ≤ 4/q
  refine ⟨mul_nonneg ha hb, (mul_le_mul_of_nonneg_left hb' ha).trans (by simpa using ha'), ?_⟩
  linarith only [ea, eb, mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'),
    show (4 : ℝ)/q = 2/q + 2/q by ring]

private theorem plane_close (f x ε : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (he : 1 - f < ε/2) (hx : |x - 1| < ε/2) : |f*x - 1| < ε := by
  calc
    |f*x - 1| ≤ |f*x - f| + |f - 1| := abs_sub_le _ _ _
    _ = f * |x - 1| + (1 - f) := by
      rw [← mul_sub_one, abs_mul, abs_of_nonneg hf, abs_of_nonpos (sub_nonpos.mpr hf')]
      ring
    _ < _ := by linarith only [he, hx, mul_le_mul_of_nonneg_right hf' (abs_nonneg (x - 1))]

theorem planes_uniform_of_estimate (g : GapEstimate.{u}) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (q : ℕ), Q ≤ q →
      ∀ (β : Type u) [Fintype β] [DecidableEq β] (D : Family β) (s : ℕ),
      Steiner D s →
      ((Fintype.card β = q^2 + q + 1 ∧ s = q+1) ∨
       (Fintype.card β = q^2 ∧ s = q)) →
      |6 * (q:ℝ)^2 * (mean D - mean (full β s)) / (Real.log (sizeR β))^2 - 1| < ε := by
  obtain ⟨N, hN⟩ := ratio_uniform_of_estimate g (ε/2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 (4 / (ε/2)))
  refine ⟨max M N, fun q hq β _ _ D s hd hplane => ?_⟩
  obtain ⟨hm, hn⟩ := max_le_iff.mp hq
  obtain ⟨hq', he⟩ := max_lt_iff.mp (hM.trans_le (Nat.cast_le.mpr hm))
  have hs : q ≤ s := by rcases hplane with h | h <;> omega
  have hn' : (s : ℝ) < sizeR β := by unfold sizeR; exact_mod_cast hd.proper
  have hs' : (q : ℝ) ≤ s := by exact_mod_cast hs
  have hr : rep β s = (q : ℝ) + 1 := by
    have hk : 0 < (s : ℝ) - 1 := by linarith only [hq', hs']
    rw [rep, div_eq_iff hk.ne', sizeR]
    rcases hplane with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;> push_cast <;> ring
  have hf : 0 ≤ (q : ℝ)^2 / (rep β s)^2 * (tau β s / prob β s) ∧
      (q : ℝ)^2 / (rep β s)^2 * (tau β s / prob β s) ≤ 1 ∧
      1 - (q : ℝ)^2 / (rep β s)^2 * (tau β s / prob β s) ≤ 4 / q := by
    rw [hr]
    exact plane_factor _ _ _ hq' hs' hn'
  have ht : 4 / (q : ℝ) < ε/2 :=
    (div_lt_iff₀ (by linarith : 0 < (q : ℝ))).mpr ((div_lt_iff₀' (half_pos hε)).mp he)
  have hx := hN β D s hd (hn.trans (hs.trans hd.proper.le))
  have hp := prob_pos D s hd
  have hr' := rep_pos D s hd
  have ht' : 0 < tau β s := lt_of_lt_of_le (by positivity) (tau_bounds D s hd).1
  have heq : 6 * (q:ℝ)^2 * (mean D - mean (full β s)) / (log (sizeR β))^2 =
      ((q : ℝ)^2 / (rep β s)^2 * (tau β s / prob β s)) * ratio D s := by
    rw [ratio, scaledGap, ← div_div, ← mul_div_assoc]
    congr 1
    field_simp
  rw [heq]
  exact plane_close _ _ _ hf.1 hf.2.1 (hf.2.2.trans_lt ht) hx

end
end SteinerTime

#print axioms SteinerTime.ratio_uniform_of_estimate
#print axioms SteinerTime.eventually_slower_of_estimate
#print axioms SteinerTime.planes_uniform_of_estimate
