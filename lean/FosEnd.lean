import FosLimit
import FosBump
import FosFubini

/-! A weighted discrepancy of fixed sign forces failure at a single quota
in each nonempty open subinterval of the unit interval. -/

namespace Fos
open MeasureTheory Filter

private theorem discrepancy_left (k : ℕ) (q : ℝ) :
    ContinuousWithinAt (discrepancy k) (Set.Iio q) q :=
  continuousWithinAt_const.mul ((power_left (2*k) k q).sub continuousWithinAt_const)

private theorem discrepancy_integrable (k : ℕ) (h : ℝ → ℝ) (hh : Continuous h) :
    IntervalIntegrable (fun q => h q * discrepancy k q) volume 0 1 := by
  have hp := (power_fubini (2*k) k h hh).1
  have hc := (hh.intervalIntegrable 0 1 (μ := volume)).mul_const (prediction (2*k) k)
  have he : (fun q => h q * discrepancy k q) =
      fun q => ((2*k:ℕ):ℝ)^2 * (h q * power (2*k) k q - h q * prediction (2*k) k) := by
    funext q
    rw [discrepancy, mul_left_comm, mul_sub]
  rw [he]
  exact (hp.sub hc).const_mul _

theorem fixed_failure
    (hint : ∀ (h d e : ℝ → ℝ) (C : ℝ), QuotaTest h d e C →
      ∀ᶠ k : ℕ in atTop, (∫ q in (0:ℝ)..1, h q * discrepancy k q) ≤ -(eps/64))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ q ∈ Set.Ioo a b, (¬ Tendsto (fun k => discrepancy k q) atTop (nhds 0)) ∧
      ¬ ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧
        ∀ᶠ k : ℕ in atTop, |power (2*k) k q - prediction (2*k) k| ≤ C * r^(2*k) := by
  obtain ⟨q,hq,hfail⟩ := fail_local discrepancy ha hab hb
    (fun k x _ => discrepancy_left k x) discrepancy_integrable
    (fun _ _ hu huv hv => local_test hu huv hv) hint
  refine ⟨q,hq,hfail,?_⟩
  rintro ⟨C,r,hC,hr,hr1,hgeom⟩
  exact hfail (geom_limit (fun k => power (2*k) k q - prediction (2*k) k)
    C r hC hr hr1 hgeom)

end Fos

#print axioms Fos.fixed_failure
