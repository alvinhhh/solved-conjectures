import GapCubes

/-! Normalizing the difference of cubes leaves a continuous one-parameter limit. -/
namespace CubicGaps

noncomputable section
open Filter Topology

def scale (r : ℝ) : ℝ := (1 + r^3) ^ (3 : ℝ)⁻¹

def curve (r : ℝ) : ℝ := (41 - 2*r^2) / (scale r)^2

def height (r : ℝ) (k : ℕ) : ℕ := ⌊r * (k : ℝ)⌋₊

def gap (r : ℝ) (k : ℕ) : ℝ := cubic (k+41) (height r k) - cubic k (height r k+2)

theorem scale_pos {r : ℝ} (hr : 0 ≤ r) : 0 < scale r :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem split_norm (a b k : ℕ) :
    cubic a b / (k : ℝ) = (((a : ℝ)/k)^3 + ((b : ℝ)/k)^3) ^ (3 : ℝ)⁻¹ := by
  have h : 0 ≤ cubic a b / (k : ℝ) := div_nonneg (cubic_nonneg a b) (by positivity)
  have he : (cubic a b / (k : ℝ)) ^ 3 =
      ((a : ℝ)/k)^3 + ((b : ℝ)/k)^3 := by rw [div_pow,cube,add_div,div_pow,div_pow]
  rw [← he]
  simpa only [Nat.cast_ofNat] using
    (Real.pow_rpow_inv_natCast h (show (3 : ℕ) ≠ 0 by decide)).symm

private theorem norm_limit {a b : ℕ → ℕ} {r : ℝ}
    (ha : Tendsto (fun k : ℕ => (a k : ℝ)/k) atTop (𝓝 1))
    (hb : Tendsto (fun k : ℕ => (b k : ℝ)/k) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ => cubic (a k) (b k) / (k : ℝ)) atTop (𝓝 (scale r)) := by
  simp_rw [split_norm]
  simpa only [one_pow, scale] using
    ((ha.pow 3).add (hb.pow 3)).rpow_const (p := (3 : ℝ)⁻¹) (Or.inr (by norm_num))

private theorem difference (k l : ℕ) (hk : 0 < k) :
    cubic (k+41) l - cubic k (l+2) =
    (123 - 6*((l : ℝ)/k)^2 + 5043*(1/(k : ℝ)) -
      12*((l : ℝ)/k)*(1/(k : ℝ)) + 68913*(1/(k : ℝ))^2) /
        ((cubic (k+41) l/(k : ℝ))^2 + cubic (k+41) l/k*(cubic k (l+2)/k) +
          (cubic k (l+2)/(k : ℝ))^2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 0 < cubic (k+41) l := by unfold cubic; positivity
  have hq := cubic_nonneg k (l+2)
  apply (eq_div_iff (by positivity)).mpr
  have hc := cube (k+41) l
  have hd := cube k (l+2)
  push_cast at hc hd
  field_simp
  linarith only [hc, hd]

theorem gap_limit {r : ℝ} (hr : 0 ≤ r) : Tendsto (gap r) atTop (𝓝 (curve r)) := by
  have hh : Tendsto (fun k : ℕ => (height r k : ℝ) / k) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun k : ℕ => (k : ℝ)/k) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [div_self (by positivity)]
  have t41 : Tendsto (fun k : ℕ => ((k+41 : ℕ) : ℝ)/k) atTop (𝓝 1) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_div,add_zero] using
      h1.add (tendsto_const_div_atTop_nhds_zero_nat (41 : ℝ))
  have t2 : Tendsto (fun k : ℕ => ((height r k+2 : ℕ) : ℝ)/k) atTop (𝓝 r) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_div,add_zero] using
      hh.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  have hu := norm_limit (a := fun k => k+41) (b := height r) t41 hh
  have hv := norm_limit (a := id) (b := fun k => height r k + 2) h1 t2
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htop : Tendsto (fun k : ℕ =>
      123 - 6*((height r k : ℝ)/k)^2 + 5043*(1/(k : ℝ)) -
      12*((height r k : ℝ)/k)*(1/(k : ℝ)) + 68913*(1/(k : ℝ))^2)
      atTop (𝓝 (123 - 6*r^2)) := by
    simpa only [mul_zero,add_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)] using
      ((((tendsto_const_nhds (x := (123 : ℝ))).sub ((hh.pow 2).const_mul 6)).add
        (hi.const_mul 5043)).sub ((hh.const_mul 12).mul hi)).add ((hi.pow 2).const_mul 68913)
  have hs := scale_pos hr
  have h := htop.div (((hu.pow 2).add (hu.mul hv)).add (hv.pow 2)) (by positivity)
  have he : (123 - 6*r^2) / (scale r^2 + scale r * scale r + scale r^2) = curve r := by
    unfold curve
    field_simp
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (difference k _ hk).symm

end
end CubicGaps
