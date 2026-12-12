import FosBaire
import FosTest
import FosNarrow
import Mathlib.Analysis.SpecificLimits.Normed

/-! Local failure of convergence and decay of the geometric remainder. -/

namespace Fos
open MeasureTheory Filter

theorem fail_local (f : ℕ → ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : ∀ n : ℕ, ∀ x ∈ Set.Ioo a b, ContinuousWithinAt (f n) (Set.Iio x) x)
    (hi : ∀ n : ℕ, ∀ h : ℝ → ℝ, Continuous h →
      IntervalIntegrable (fun x => h x * f n x) volume 0 1)
    (hl : ∀ u v : ℝ, 0 < u → u < v → v < 1 →
      ∃ (h d e : ℝ → ℝ) (C : ℝ), QuotaTest h d e C ∧
        ∀ x : ℝ, x ∉ Set.Icc u v → h x = 0)
    (hint : ∀ (h d e : ℝ → ℝ) (C : ℝ), QuotaTest h d e C →
      ∀ᶠ n : ℕ in atTop, (∫ x in (0:ℝ)..1, h x * f n x) ≤ -(eps/64)) :
    ∃ q ∈ Set.Ioo a b, ¬ Tendsto (fun n => f n q) atTop (nhds 0) := by
  by_contra! hlim
  have he : 0 < eps := by unfold eps; positivity
  obtain ⟨u, v, hau, huv, hvb, N, hN⟩ :=
    fixed_interval f hab (show 0 < eps / 128 by positivity) hc hlim
  obtain ⟨h, d, e, C, ht, hs⟩ := hl u v (ha.trans_lt hau) huv (hvb.trans_le hb)
  obtain ⟨n, hn, hneg⟩ := ((eventually_ge_atTop N).and (hint h d e C ht)).exists
  have hlow : (∫ x in (0:ℝ)..1, h x * (-(eps / 128))) ≤
      ∫ x in (0:ℝ)..1, h x * f n x := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((ht.continuous.intervalIntegrable 0 1).mul_const _) (hi n h ht.continuous) ?_
    intro x _
    by_cases hx : x ∈ Set.Icc u v
    · exact mul_le_mul_of_nonneg_left (abs_le.mp (hN n hn x hx)).1 (ht.nonneg x)
    · simp only [hs x hx, zero_mul, le_refl]
  rw [intervalIntegral.integral_mul_const, ht.norm, one_mul] at hlow
  linarith

theorem geom_limit (g : ℕ → ℝ) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 < r) (hr1 : r < 1)
    (hb : ∀ᶠ k : ℕ in atTop, |g k| ≤ C * r^(2*k)) :
    Tendsto (fun k : ℕ => ((2*k:ℕ):ℝ)^2 * g k) atTop (nhds 0) := by
  have heven : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (by decide : 0 < 2)) tendsto_id
  have hmajor := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hr.le hr1).comp heven).const_mul C
  rw [mul_zero] at hmajor
  rw [tendsto_zero_iff_abs_tendsto_zero] at hmajor ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hmajor
  filter_upwards [hb] with k hk
  change |((2*k:ℕ):ℝ)^2 * g k| ≤ |C * (((2*k:ℕ):ℝ)^2 * r^(2*k))|
  rw [mul_left_comm C, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hC (pow_nonneg hr.le _))]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

end Fos

#print axioms Fos.fail_local
#print axioms Fos.geom_limit
