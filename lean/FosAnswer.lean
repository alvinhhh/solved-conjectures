import FosAverage
import FosEnd
import FosLaw

/-! The exponential remainder in the intermediate-rank prediction fails at fixed quotas. -/

namespace Fos
open MeasureTheory Filter Finset SSI
noncomputable section

/-- Expected power of raw rank k, counting labelled permutations explicitly. -/
def orderPower (n k : ℕ) (q : ℝ) : ℝ :=
  ∫ y, (∑ i, if ranked (fun j => raw (y j)) k i then
    (GLT.orderMean i (fun S => if W (weights y) S < q ∧
      q ≤ W (weights y) S + weights y i then 1 else 0) : ℝ)
    else 0) ∂cube n

/-- The main term for p = 1/2, expressed by the two conditional integrals. -/
def mixedPrediction (n k : ℕ) : ℝ :=
  ∫ y, raw (rankValue y k) / ((n:ℝ) * conditionalMix (rankValue y k)) ∂cube n

/-- Error for 2k observations and the lower median. -/
def error (k : ℕ) (q : ℝ) : ℝ :=
  orderPower (2*k) k q - mixedPrediction (2*k) k

theorem power_eq (n k : ℕ) (hn : 0 < n) (q : ℝ) :
    power n k q = orderPower n k q := by
  unfold power orderPower
  apply integral_congr_ae
  filter_upwards [cube_bounds n] with y hy
  have hw := (sample_weights hn y hy).1
  unfold pivot
  refine sum_congr rfl fun i _ => ?_
  have hr : ranked (fun j => raw (y j)) k i ↔ ranked y k i := by
    unfold ranked
    simp only [raw_strictMono.lt_iff_lt]
  simp only [hr, order_bridge (weights y) hw q i]

theorem error_eq (k : ℕ) (hk : 1 ≤ k) (q : ℝ) :
    error k q = power (2*k) k q - prediction (2*k) k := by
  rw [error, mixedPrediction, power_eq (2*k) k (by omega), prediction_eq (2*k) k hk (by omega)]

/-- Every open quota interval contains a fixed quota witnessing failure along even sizes.
In particular no geometric error bound, even with quota-dependent constants, holds there. -/
theorem counterexample {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ q ∈ Set.Ioo a b,
      (¬ Tendsto (fun k : ℕ => ((2*k:ℕ):ℝ)^2 * error k q) atTop (nhds 0)) ∧
      ¬ ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧
        ∀ᶠ k : ℕ in atTop, |error k q| ≤ C * r^(2*k) := by
  obtain ⟨q,hq,hlim,_⟩ := fixed_failure negative_average ha hab hb
  have he : (fun k : ℕ => ((2*k:ℕ):ℝ)^2 * error k q) =ᶠ[atTop] (fun k => discrepancy k q) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [error_eq k hk, discrepancy]
  have hfail := fun h => hlim (Tendsto.congr' he h)
  refine ⟨q,hq,hfail,?_⟩
  rintro ⟨C,r,hC,hr,hr1,hgeom⟩
  exact hfail (geom_limit (fun k => error k q) C r hC hr hr1 hgeom)

end
end Fos

#print axioms Fos.power_eq
#print axioms Fos.error_eq
#print axioms Fos.counterexample
#print axioms Fos.orderPower
#print axioms Fos.mixedPrediction
#print axioms Fos.error
