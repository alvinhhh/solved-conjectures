import HungSample
import HungProfile

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set HungProfile
open scoped Classical

def powerD (r : ℕ) (x : ℝ) : ℝ := (r : ℝ) * x ^ (r - 1)

def cubicD (x : ℝ) : ℝ := 2 + 126 * (2*x - 1)^2

theorem power_hasDerivAt (r : ℕ) (x : ℝ) :
    HasDerivAt (quant (power r)) (powerD r x) x := by
  rw [show quant (power r) = fun t => t ^ r from funext (power_quant r)]
  exact hasDerivAt_pow r x

theorem cubic_hasDerivAt (x : ℝ) :
    HasDerivAt (quant cubic) (cubicD x) x := by
  rw [show quant cubic = fun t => 22 + (2*t-1) + 21*(2*t-1)^3 from funext cubic_quant]
  have hd : HasDerivAt (fun t : ℝ => 2*t-1) 2 x :=
    (hasDerivAt_const_mul (x := x) (2 : ℝ)).sub_const 1
  have hD : cubicD x = 2 + 21 * ((↑(3 : ℕ) : ℝ) * (2*x-1)^(3-1 : ℕ) * 2) := by
    norm_num [cubicD]
    ring
  rw [hD]
  exact (hd.const_add 22).add ((hd.pow 3).const_mul 21)

theorem powerD_continuous (r : ℕ) : Continuous (powerD r) := by
  unfold powerD
  fun_prop

theorem cubicD_continuous : Continuous cubicD := by
  unfold cubicD
  fun_prop

theorem powerD_pos {r : ℕ} (hr : 2 ≤ r) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < powerD r x := by
  have hr' : 0 < r := by omega
  exact mul_pos (Nat.cast_pos.mpr hr') (pow_pos hx.1 _)

theorem cubicD_pos (x : ℝ) : 0 < cubicD x := by
  unfold cubicD
  positivity

theorem power_quant_continuous (r : ℕ) : Continuous (quant (power r)) :=
  continuous_iff_continuousAt.mpr fun x => (power_hasDerivAt r x).continuousAt

theorem cubic_quant_continuous : Continuous (quant cubic) :=
  continuous_iff_continuousAt.mpr fun x => (cubic_hasDerivAt x).continuousAt

theorem power_quant_zero {r : ℕ} (hr : 2 ≤ r) : quant (power r) 0 = 0 := by
  rw [power_quant, zero_pow (by omega : r ≠ 0)]

theorem power_quant_one (r : ℕ) : quant (power r) 1 = 1 := by
  rw [power_quant, one_pow]

theorem cubic_quant_zero : quant cubic 0 = 0 := by norm_num [cubic_quant]
theorem cubic_quant_half : quant cubic (1/2) = 22 := by norm_num [cubic_quant]
theorem cubic_quant_one : quant cubic 1 = 44 := by norm_num [cubic_quant]

private theorem power_preimage {r : ℕ} (hr : 2 ≤ r) :
    Ioo (0 : ℝ) 1 ⊆ quant (power r) '' Ioo 0 1 := by
  simpa only [power_quant_zero hr, power_quant_one] using
    intermediate_value_Ioo zero_le_one (power_quant_continuous r).continuousOn

private theorem cubic_preimage : Ioo (0 : ℝ) 44 ⊆ quant cubic '' Ioo 0 1 := by
  simpa only [cubic_quant_zero, cubic_quant_one] using
    intermediate_value_Ioo zero_le_one cubic_quant_continuous.continuousOn

/-- On the open support the density decreases strictly for every power above one. -/
theorem power_density_shape {r : ℕ} (hr : 2 ≤ r) {h : ℝ → ℝ}
    (hh : ∀ x ∈ Ioo (0 : ℝ) 1, h (quant (power r) x) = (powerD r x)⁻¹) :
    (∀ y ∈ Ioo (0 : ℝ) 1, 0 < h y) ∧ StrictAntiOn h (Ioo 0 1) := by
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := power_preimage hr hy
    rw [hh x hx]
    exact inv_pos.mpr (powerD_pos hr x hx)
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := power_preimage hr ha
    obtain ⟨y, hy, rfl⟩ := power_preimage hr hb
    have hr' : 0 < r := by omega
    have hxy := ((power_strict hr').lt_iff_lt (mem_Icc_of_Ioo hx) (mem_Icc_of_Ioo hy)).mp hab
    rw [hh y hy, hh x hx, inv_lt_inv₀ (powerD_pos hr y hy) (powerD_pos hr x hx)]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1.le (by omega : r - 1 ≠ 0))
      (Nat.cast_pos.mpr hr')

theorem cubicD_symmetric (x : ℝ) : cubicD (1-x) = cubicD x := by
  unfold cubicD
  ring

/-- The reflected density agrees everywhere, including off the open support. -/
theorem cubic_density_shape {h : ℝ → ℝ}
    (hh : ∀ x ∈ Ioo (0 : ℝ) 1, h (quant cubic x) = (cubicD x)⁻¹)
    (hz : ∀ y ∉ Ioo (0 : ℝ) 44, h y = 0) :
    (∀ y ∈ Ioo (0 : ℝ) 44, 0 < h y) ∧ (∀ y, h (44-y) = h y) ∧
    StrictMonoOn h (Ioc 0 22) ∧ StrictAntiOn h (Ico 22 44) := by
  have hs : ∀ y, h (44-y) = h y := by
    intro y
    by_cases hy : y ∈ Ioo (0 : ℝ) 44
    · obtain ⟨x, hx, rfl⟩ := cubic_preimage hy
      have hx' : 1-x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [← cubic_symmetric, hh _ hx', hh x hx, cubicD_symmetric]
    · have hy' : 44-y ∉ Ioo (0 : ℝ) 44 := by
        intro hmem
        exact hy ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      rw [hz _ hy', hz _ hy]
  have hd : StrictAntiOn h (Ico 22 44) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := cubic_preimage (show a ∈ Ioo (0 : ℝ) 44 from
      ⟨by linarith [ha.1], ha.2⟩)
    obtain ⟨y, hy, rfl⟩ := cubic_preimage (show b ∈ Ioo (0 : ℝ) 44 from
      ⟨by linarith [hb.1], hb.2⟩)
    have hmid : 1/2 ≤ x := cubic_strict.le_iff_le.mp (cubic_quant_half.le.trans ha.1)
    have hxy := cubic_strict.lt_iff_lt.mp hab
    rw [hh y hy, hh x hx, inv_lt_inv₀ (cubicD_pos y) (cubicD_pos x)]
    unfold cubicD
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (by linarith : 2*x-1 < 2*y-1) (by linarith) (by decide : 2 ≠ 0))
      (by norm_num : (0 : ℝ) < 126)) 2
  refine ⟨?_, hs, ?_, hd⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := cubic_preimage hy
    rw [hh x hx]
    exact inv_pos.mpr (cubicD_pos x)
  · intro a ha b hb hab
    rw [← hs a, ← hs b]
    exact hd ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)

end HungSample
