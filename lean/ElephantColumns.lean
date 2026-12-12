import ElephantUniformBasic
import ElephantFubini

open MeasureTheory Real Set Elephant.Inversion Filter
noncomputable section
namespace Elephant.Interpolation.Lift

structure Bounds : Prop where
  den : ∀ {x z : ℝ}, |x| ≤ 1 → |z| ≤ 1 → Density (3/4) (U x z)
  costU : ∀ {x z : ℝ}, |x| ≤ 1 → |z| ≤ 1 → x ≠ 0 → z ≠ 0 →
    cost (3/4) (U x z) ≤ 8 * weight (3/4) x * weight (3/4) z
  zero : ∀ z : ℝ, cost (3/4) (U 0 z) = 4 * weight (3/4) z
  val : ∀ {x z : ℝ}, |x| ≤ 1 → |z| ≤ 1 → |U x z 0| ≤ weight (3/4) x * weight (3/4) z
  rem : ∀ {x z : ℝ}, |x| ≤ 1 → |z| ≤ 1 → x ≠ 0 → z ≠ 0 → Density (3/2) (UR x z)
  costR : ∀ {x z : ℝ}, |x| ≤ 1 → |z| ≤ 1 → x ≠ 0 → z ≠ 0 →
    cost (3/2) (UR x z) ≤ 4 * weight (3/4) x * weight (3/4) z

theorem moment_smul (a : ℝ) (d : ℝ → ℝ) (n : ℕ) :
    moment (fun y => a * d y) n = a * moment d n := by
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem scaled {a b A : ℝ} {d : ℝ → ℝ} (hA : 0 ≤ A)
    (hd : a ≠ 0 → Density b d ∧ |a| * cost b d ≤ A) :
    Density b (fun y => a * d y) ∧ cost b (fun y => a * d y) ≤ A := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, cost, abs_zero, mul_zero, integral_zero]
    exact ⟨⟨measurable_const, fun _ _ => rfl, by simp,
      by simp⟩, hA⟩
  obtain ⟨h,hc⟩ := hd ha
  have he : (fun y => weight b y * |a * d y|) = fun y => |a| * (weight b y * |d y|) := by
    ext y
    rw [abs_mul, mul_left_comm]
  refine ⟨⟨measurable_const.mul h.meas, fun y hy => by rw [h.support y hy, mul_zero],
    h.int.const_mul _, ?_⟩, ?_⟩
  · rw [he]; exact h.weighted.const_mul _
  · rw [cost, he, integral_const_mul]; exact hc

theorem rem_moment (B : Bounds) {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) (hne : x ≠ z)
    (n : ℕ) : moment (UR x z) (2*n) =
      mix (atom x) (atom z) (2*n) - (2 * U x z 0) / ((2*n : ℕ) + 1 : ℝ) := by
  let I := Icc (-1 : ℝ) 1
  have he : (fun y => y^(2*n) * UR x z y) =
      I.indicator (fun y => y^(2*n) * U x z y - y^(2*n) * U x z 0) := by
    ext y
    by_cases hy : y ∈ I <;> simp only [I] at hy ⊢ <;> simp [UR, hy, mul_sub]
  have hmain : (∫ y in I, y^(2*n) * U x z y) = moment (U x z) (2*n) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [U_support hx hz (lt_of_not_ge fun h => hy (abs_le.mp h)), mul_zero]
  have hc : (∫ y in I, y^(2*n) * U x z 0) = (2 * U x z 0) / ((2*n : ℕ) + 1 : ℝ) := by
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow,
      pow_succ (-1 : ℝ), (even_two_mul n).neg_one_pow, one_pow]
    ring
  rw [moment, he, integral_indicator measurableSet_Icc,
    integral_sub (density_pow_int (B.den hx hz) _).integrableOn
      (show Continuous (fun y : ℝ => y^(2*n) * U x z 0) by fun_prop).integrableOn_Icc,
    hmain, U_moment hne, hc]

variable {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {f g : ℝ → ℝ}
  {K L : ℝ} {F G : SeqR}

theorem zero_mix (B : Bounds) (hf : Input μ f K F) :
    Small (4*K) (mix (atom 0) F) := by
  let D := fun x y => f x * U 0 x y
  have hm : Measurable (Function.uncurry D) :=
    (hf.meas.comp measurable_fst).mul (measurable_U measurable_const measurable_fst measurable_snd)
  have hd : ∀ᵐ x ∂μ, Density (3/4) (D x) ∧ cost (3/4) (D x) ≤ 4 * bill f x := by
    filter_upwards [hf.supp] with x hx
    apply scaled (mul_nonneg (by norm_num) (bill_nn f x))
    intro h
    refine ⟨B.den (by norm_num) (hx h), ?_⟩
    rw [B.zero, bill]
    exact le_of_eq (by ring)
  obtain ⟨w,hw,hc,he⟩ := collapse (by norm_num : (0:ℝ) ≤ 3/4) hm (hf.finite.const_mul 4) hd
  rw [integral_const_mul] at hc
  refine ⟨w, hw, hc.trans (mul_le_mul_of_nonneg_left hf.bound (by norm_num)), ?_⟩
  funext n
  have hz (A : SeqR) : mix (atom 0) A n = A n / (n+1 : ℝ) := by
    unfold mix atom
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
  rw [he, hz F, ← hf.moments, ← integral_div]
  apply integral_congr_ae
  filter_upwards [hf.nz] with x hx
  unfold D
  rw [moment_smul, U_moment (Ne.symm hx), hz, atom]
  ring

theorem estimate {x z u v c d : ℝ} (hc : c ≤ 8)
    (hd : d ≤ c * weight (3/4) x * weight (3/4) z) :
    |u*v| * d ≤ 8 * ((weight (3/4) x * |u|) * (weight (3/4) z * |v|)) := by
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (wt_pos (3/4) x))
    (wt_pos (3/4) z)
  refine (mul_le_mul_of_nonneg_left (hd.trans h) (abs_nonneg (u*v))).trans_eq ?_
  rw [abs_mul]
  ring

end Elephant.Interpolation.Lift
