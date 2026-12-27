import Mathlib

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace ExternalityKernel

/-- The FCFS weight, extended to every real jump location. -/
def h (v x s : ℝ) : ℝ := max 0 (min x (v + x - s))

/-- A finite counted-jump process. Repeated locations are allowed. -/
def jumpProcess {ι : Type*} (J : Finset ι) (s N : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ J, if s j ≤ t then N j else 0

theorem h_nonneg (v x s : ℝ) : 0 ≤ h v x s :=
  le_max_left _ _

theorem h_le {v x s : ℝ} (hx : 0 ≤ x) : h v x s ≤ x :=
  max_le hx (min_le_left _ _)

theorem h_eq_plateau {v x s : ℝ} (hx : 0 ≤ x) (hs : s ≤ v) :
    h v x s = x := by
  unfold h
  rw [min_eq_left (by linarith), max_eq_right hx]

theorem h_eq_ramp {v x s : ℝ} (hvs : v ≤ s) (hs : s ≤ v + x) :
    h v x s = v + x - s := by
  unfold h
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem h_eq_zero {v x s : ℝ} (hx : 0 ≤ x) (hs : v + x ≤ s) :
    h v x s = 0 := by
  unfold h
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem continuous_h (v x : ℝ) : Continuous (h v x) := by
  unfold h
  exact continuous_const.max
    (continuous_const.min (continuous_const.sub continuous_id))

private theorem singleJump_intervalIntegrable (v s N a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => if s ≤ v + y then N else 0) volume a b := by
  have hm : MeasurableSet {y : ℝ | s ≤ v + y} :=
    measurableSet_le measurable_const (measurable_const.add measurable_id)
  have hc : IntervalIntegrable (fun _ : ℝ => N) volume a b := intervalIntegrable_const
  change IntervalIntegrable ({y : ℝ | s ≤ v + y}.indicator (fun _ => N)) volume a b
  exact ⟨hc.1.indicator hm, hc.2.indicator hm⟩

/-- Integrating one counted jump gives its FCFS mark. Endpoint values do not affect the integral. -/
theorem integral_singleJump {v x s : ℝ} (hx : 0 ≤ x) (N : ℝ) :
    (∫ y in 0..x, if s ≤ v + y then N else 0) = N * h v x s := by
  by_cases hsv : s ≤ v
  · have heq : (∫ y in 0..x, if s ≤ v + y then N else 0) = ∫ _ in 0..x, N := by
      apply intervalIntegral.integral_congr_Ioo_of_le hx
      intro y hy
      exact ite_eq_left (by linarith [hy.1])
    rw [heq, intervalIntegral.integral_const, h_eq_plateau hx hsv]
    simp only [sub_zero, smul_eq_mul]
    ring
  · have hvs : v < s := lt_of_not_ge hsv
    by_cases hTs : v + x ≤ s
    · have heq : (∫ y in 0..x, if s ≤ v + y then N else 0) = ∫ _ in 0..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hx
        intro y hy
        exact ite_eq_right (by linarith [hy.2])
      rw [heq, intervalIntegral.integral_zero, h_eq_zero hx hTs, mul_zero]
    · have hsT : s < v + x := lt_of_not_ge hTs
      have hr0 : 0 ≤ s - v := by linarith
      have hrx : s - v ≤ x := by linarith
      have hi0 :
          (∫ y in 0..s - v, if s ≤ v + y then N else 0) = ∫ _ in 0..s - v, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hr0
        intro y hy
        exact ite_eq_right (by linarith [hy.2])
      have hi1 :
          (∫ y in s - v..x, if s ≤ v + y then N else 0) = ∫ _ in s - v..x, N := by
        apply intervalIntegral.integral_congr_Ioo_of_le hrx
        intro y hy
        exact ite_eq_left (by linarith [hy.1])
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (singleJump_intervalIntegrable v s N 0 (s - v))
        (singleJump_intervalIntegrable v s N (s - v) x)]
      rw [hi0, hi1, intervalIntegral.integral_zero, intervalIntegral.integral_const,
        h_eq_ramp hvs.le hsT.le]
      simp only [zero_add, smul_eq_mul]
      ring

/-- The finite-jump form of the FCFS transform in JLB (10).
The identity permits arbitrary real marks and locations, hence applies in particular to
positive jump times and nonnegative customer counts. -/
theorem finiteJump_transform {ι : Type*} (J : Finset ι) (s N : ι → ℝ)
    {v x : ℝ} (hx : 0 ≤ x) :
    (∫ y in 0..x, jumpProcess J s N (v + y)) = ∑ j ∈ J, N j * h v x (s j) := by
  unfold jumpProcess
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => singleJump_intervalIntegrable v (s j) (N j) 0 x)]
  exact Finset.sum_congr rfl (fun j _ => integral_singleJump hx (N j))

/-- The same identity for natural customer counts. -/
theorem finiteJump_transform_nat {ι : Type*} (J : Finset ι) (s : ι → ℝ) (N : ι → ℕ)
    {v x : ℝ} (hx : 0 ≤ x) :
    (∫ y in 0..x, jumpProcess J s (fun j => (N j : ℝ)) (v + y)) =
      ∑ j ∈ J, (N j : ℝ) * h v x (s j) :=
  finiteJump_transform J s (fun j => (N j : ℝ)) hx

/-- The real-power moment of the FCFS location weight. -/
theorem integral_h_rpow {v x ν : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (hν : 0 < ν) :
    (∫ s in 0..v + x, (h v x s) ^ ν) = x ^ ν * (v + x / (ν + 1)) := by
  have hc : Continuous (fun s : ℝ => (h v x s) ^ ν) :=
    (Real.continuous_rpow_const hν.le).comp (continuous_h v x)
  have hplateau : (∫ s in 0..v, (h v x s) ^ ν) = v * x ^ ν := by
    calc
      (∫ s in 0..v, (h v x s) ^ ν) = ∫ _ in 0..v, x ^ ν := by
        apply intervalIntegral.integral_congr_Ioo_of_le hv
        intro s hs
        dsimp only
        rw [h_eq_plateau hx hs.2.le]
      _ = v * x ^ ν := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hramp :
      (∫ s in v..v + x, (h v x s) ^ ν) = x ^ (ν + 1) / (ν + 1) := by
    calc
      (∫ s in v..v + x, (h v x s) ^ ν) = ∫ s in v..v + x, (v + x - s) ^ ν := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro s hs
        dsimp only
        rw [h_eq_ramp hs.1.le hs.2.le]
      _ = ∫ t in (v + x) - (v + x)..(v + x) - v, t ^ ν :=
        intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ ν) (v + x)
      _ = ∫ t in 0..x, t ^ ν := by
        congr 1 <;> ring
      _ = (x ^ (ν + 1) - (0 : ℝ) ^ (ν + 1)) / (ν + 1) :=
        _root_.integral_rpow (Or.inl (by linarith))
      _ = x ^ (ν + 1) / (ν + 1) := by
        rw [Real.zero_rpow (by linarith : ν + 1 ≠ 0), sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 v) (hc.intervalIntegrable v (v + x)), hplateau, hramp]
  rw [Real.rpow_add_one' hx (by linarith : ν + 1 ≠ 0)]
  ring

/-- The LCFS weight counts the service windows covering the jump location. -/
def q {κ : Type*} (K : Finset κ) (w : κ → ℝ) (x s : ℝ) : ℝ :=
  ((K.filter fun k => w k < s ∧ s ≤ w k + x).card : ℝ)

theorem q_eq_sum {κ : Type*} (K : Finset κ) (w : κ → ℝ) (x s : ℝ) :
    q K w x s = ∑ k ∈ K, if w k < s ∧ s ≤ w k + x then (1 : ℝ) else 0 := by
  classical
  unfold q
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> norm_num

/-- The drain-time function associated with finite excursion durations. -/
def drainTime {ι : Type*} (J : Finset ι) (s B : ι → ℝ) (t : ℝ) : ℝ :=
  t + jumpProcess J s B t

theorem jumpProcess_increment {ι : Type*} (J : Finset ι) (s B : ι → ℝ)
    {w x : ℝ} (hx : 0 ≤ x) :
    jumpProcess J s B (w + x) - jumpProcess J s B w =
      ∑ j ∈ J, if w < s j ∧ s j ≤ w + x then B j else 0 := by
  unfold jumpProcess
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hsw : s j ≤ w
  · have hsx : s j ≤ w + x := by linarith
    simp [hsw, hsx, not_lt_of_ge hsw]
  · have hws : w < s j := lt_of_not_ge hsw
    by_cases hsx : s j ≤ w + x <;> simp [hsw, hws, hsx]

/-- The finite LCFS transform, including its deterministic initial-customer contribution. -/
theorem lcfs_finite_transform {ι κ : Type*} (J : Finset ι) (s B : ι → ℝ)
    (K : Finset κ) (w : κ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ k ∈ K, (drainTime J s B (w k + x) - drainTime J s B (w k))) =
      (K.card : ℝ) * x + ∑ j ∈ J, B j * q K w x (s j) := by
  classical
  have hterm (k : κ) :
      drainTime J s B (w k + x) - drainTime J s B (w k) =
        x + ∑ j ∈ J, if w k < s j ∧ s j ≤ w k + x then B j else 0 := by
    unfold drainTime
    calc
      w k + x + jumpProcess J s B (w k + x) - (w k + jumpProcess J s B (w k)) =
          x + (jumpProcess J s B (w k + x) - jumpProcess J s B (w k)) := by ring
      _ = x + ∑ j ∈ J, if w k < s j ∧ s j ≤ w k + x then B j else 0 := by
        rw [jumpProcess_increment J s B hx]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hconstant : (∑ _k ∈ K, x) = (K.card : ℝ) * x := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hconstant]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [q_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

#print axioms h
#print axioms jumpProcess
#print axioms h_nonneg
#print axioms h_le
#print axioms h_eq_plateau
#print axioms h_eq_ramp
#print axioms h_eq_zero
#print axioms continuous_h
#print axioms integral_singleJump
#print axioms finiteJump_transform
#print axioms finiteJump_transform_nat
#print axioms integral_h_rpow
#print axioms q
#print axioms q_eq_sum
#print axioms drainTime
#print axioms jumpProcess_increment
#print axioms lcfs_finite_transform

end ExternalityKernel
