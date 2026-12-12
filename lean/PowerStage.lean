import PowerMid
import Mathlib.Algebra.BigOperators.Ring.Finset
import PowerSmall
import PowerLarge

/-! The charge on a full two-period interval pays for the outgoing reserve.
When the interval is cut short, the net charge needs just the entrance amount. -/
namespace RationalPower.Balance

private theorem pair_sum {x y : ℕ} (hyx : y ≤ x) :
    isum x (x+y) (fun j => charge j x + charge j y) = G x y := by
  have h : x ≤ x+y := by omega
  have hn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  have hy : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
  change (∑ j ∈ Finset.Ico x (x+y), (charge j x + charge j y)) = _
  rw [Finset.sum_add_distrib]
  change isum x (x+y) (fun j => charge j x) + isum x (x+y) (fun j => charge j y) = _
  rw [sum_charge h, sum_charge h]
  simp only [energy, G, pos, Nat.cast_add]
  rw [max_eq_right (show (0 : ℝ) ≤ (x : ℝ) + y - x by linarith only [hn]),
    max_eq_left (show (x : ℝ) + y - 2*x ≤ 0 by linarith only [hy]),
    max_eq_left (show (x : ℝ) - x ≤ 0 by linarith),
    max_eq_left (show (x : ℝ) - 2*x ≤ 0 by linarith only [hn,hy]),
    max_eq_right (show (0 : ℝ) ≤ (x : ℝ) + y - y by linarith only [hn,hy]),
    max_eq_right (show (0 : ℝ) ≤ (x : ℝ) + y - 2*y by linarith only [hy]),
    max_eq_right (show (0 : ℝ) ≤ (x : ℝ) - y by linarith only [hy])]
  rcases le_total (x : ℝ) (2*y) with hle | hle
  · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]
    ring

theorem stage_full {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1)
    {x y : ℕ} (hy : 0 < y) (hyx : y ≤ x) :
    isum x (x+y) (fun j => charge j x + charge j y - 2*c φ*mid j)
      + R φ (x+y : ℕ) y ≤ B φ x y := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hyx' : (y : ℝ) ≤ x := by exact_mod_cast hyx
  have hs : G x y + R φ ((x : ℝ)+y) y ≤ B φ x y + W φ x y :=
    (le_total (x : ℝ) (φ*y)).elim (stage_small hp he hy' hyx') (stage_large hp he hy' hyx')
  have hsum := sum_mid (a := x) (b := x+y) (by omega)
  have hg := pair_sum hyx
  unfold isum at hg hsum ⊢
  rw [Finset.sum_sub_distrib, hg, ← Finset.mul_sum, hsum, Nat.cast_add]
  unfold W at hs
  linarith only [hs]

private theorem short_charge {x y i : ℕ} (hyx : y ≤ x) (hi : i ∈ Finset.Ico x (x+y)) :
    charge i x = mid i - x := by
  have hl : (x : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
  have hu : (i : ℝ) + 1 ≤ 2 * (x : ℝ) := by
    have hi' := (Finset.mem_Ico.mp hi).2
    exact_mod_cast (show i + 1 ≤ 2*x by omega)
  unfold charge pos mid
  rw [max_eq_right (by linarith only [hl]), min_eq_right (by linarith only [hu])]

theorem stage_prefix {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1)
    {x y v : ℕ} (hy : 0 < y) (hyx : y ≤ x) (hxv : x ≤ v) (hv : v ≤ x+y) :
    isum x v (fun j => charge j x + charge j y - 2*c φ*mid j) ≤ B φ x y := by
  have hc : 0 ≤ 1 - 2*c φ := by
    have hg := (golden_bounds hp he).1
    unfold c
    linarith only [hg]
  refine (prefix_max _ hxv hv ?_).trans (max_le ?_ ?_)
  · intro i hi j hj hij
    have hm : mid i ≤ mid j := add_le_add (Nat.cast_le.mpr hij) le_rfl
    have hf : charge i y ≤ charge j y :=
      min_le_min le_rfl (max_le_max le_rfl (sub_le_sub hm le_rfl))
    rw [short_charge hyx hi, short_charge hyx hj]
    linarith only [mul_le_mul_of_nonneg_left hm hc,hf]
  · exact le_trans (le_max_left 0 (L φ x y)) (le_max_left _ _)
  · exact (le_add_of_nonneg_right (show 0 ≤ R φ (x+y : ℕ) y from le_max_left _ _)).trans
      (stage_full hp he hy hyx)

end RationalPower.Balance
