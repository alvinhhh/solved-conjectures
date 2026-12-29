import SharedModel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace OrderCover
open Filter

private theorem rate_limit (u : ℕ → ℕ) (pos : ∀ d, 0 < M d)
    (bounds : ∀ d : ℕ, 5 ≤ d → L d ≤ u d ∧
      ((u d : ℝ) - L d) * Real.sqrt d ≤ 30 * L d) :
    Tendsto (fun d => (u d : ℝ) / L d) atTop (nhds 1) := by
  have upper : Tendsto (fun d : ℕ => 1 + 30 / Real.sqrt d) atTop (nhds (1 : ℝ)) := by
    have hs : Tendsto (fun d : ℕ => Real.sqrt d) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using (hs.const_div_atTop 30).const_add 1
  have hp (d : ℕ) (hd : 5 ≤ d) : 0 < (L d : ℝ) := by
    exact_mod_cast (Nat.mul_pos (show 0 < d by omega) (pos (d - 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 5] with d hd
    rw [le_div_iff₀ (hp d hd), one_mul]
    exact_mod_cast (bounds d hd).1
  · filter_upwards [eventually_ge_atTop 5] with d hd
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
    rw [← sub_le_iff_le_add', div_sub_one (hp d hd).ne', div_le_div_iff₀ (hp d hd) hs]
    exact (bounds d hd).2

theorem ratio_rate (u : ℕ → ℕ)
    (est : ∀ d, 5 ≤ d → ∃ r : ℕ, r = Nat.log 2 d ∧ r^2 ≤ 2*d ∧ L d ≤ u d ∧
      u d ≤ L d + 2^(d-1) + (2*r+2)*M d)
    (lo : ∀ d : ℕ, 4^d ≤ 2*(d+1)*(M d)^2)
    (hi : ∀ d : ℕ, (d+1)*(M d)^2 ≤ 2*4^d)
    (mono : ∀ d : ℕ, M (d+1) ≤ 2*M d) (pos : ∀ d, 0 < M d) :
    (∀ d : ℕ, 5 ≤ d → ((u d : ℝ) - L d)*Real.sqrt d ≤ 30 * L d ∧
      ((u d : ℝ) - L d - 2^(d-1))*Real.sqrt d ≤ 10*((Nat.log 2 d : ℝ)+1)*2^d) ∧
    Tendsto (fun d => (u d : ℝ) / L d) atTop (nhds 1) := by
  suffices rates : ∀ d : ℕ, 5 ≤ d → ((u d : ℝ) - L d)*Real.sqrt d ≤ 30 * L d ∧
      ((u d : ℝ) - L d - 2^(d-1))*Real.sqrt d ≤ 10*((Nat.log 2 d : ℝ)+1)*2^d by
    refine ⟨rates, rate_limit u pos ?_⟩
    intro d hd
    obtain ⟨_, _, _, hlu, _⟩ := est d hd
    exact ⟨hlu, (rates d hd).1⟩
  intro d hd
  obtain ⟨r, hr, hr2, _, hu⟩ := est d hd
  rw [← hr]
  have hsucc : d - 1 + 1 = d := by omega
  have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  have hpow (n : ℕ) : (4 : ℝ)^n = ((2 : ℝ)^n)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hub : (u d : ℝ) ≤ L d + (2 : ℝ)^(d-1) + (2*(r : ℝ)+2)*M d := by
    exact_mod_cast hu
  constructor
  · have hl := lo (d - 1)
    rw [hsucc] at hl
    have hl' : (4 : ℝ)^(d-1) ≤ 2*d*(M (d-1) : ℝ)^2 := by exact_mod_cast hl
    have hp : (2 : ℝ)^(d-1) ≤ 2 * Real.sqrt d * M (d-1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [← hpow, mul_pow, mul_pow, hsq]
      linarith only [hl', show 0 ≤ (d : ℝ)*(M (d-1) : ℝ)^2 by positivity]
    have hm := mono (d - 1)
    rw [hsucc] at hm
    have hm' : (M d : ℝ) ≤ 2 * M (d-1) := by exact_mod_cast hm
    have hr' : (r : ℝ) ≤ 2 * Real.sqrt d := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, hsq]
      linarith only [show (r : ℝ)^2 ≤ 2*d by exact_mod_cast hr2, Nat.cast_nonneg (α := ℝ) d]
    have hcoef : 2*(r : ℝ)+2 ≤ 6*Real.sqrt d := by linarith only [hr', hs]
    have herr : (u d : ℝ) - L d ≤ 14 * Real.sqrt d * M (d-1) := by
      linarith only [hub, hp, mul_le_mul hcoef hm' (by positivity) (by positivity)]
    calc
      _ ≤ 14 * Real.sqrt d * M (d-1) * Real.sqrt d :=
        mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg _)
      _ = 14 * (L d : ℝ) := by
        conv_rhs => rw [L, Nat.cast_mul, ← hsq]
        ring
      _ ≤ 30 * (L d : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) (L d)]
  · have hi' : ((d : ℝ)+1)*(M d : ℝ)^2 ≤ 2*(4 : ℝ)^d := by exact_mod_cast hi d
    have hm : (M d : ℝ) * Real.sqrt d ≤ 2 * (2 : ℝ)^d := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, hsq, mul_pow, ← hpow]
      linarith only [hi', sq_nonneg (M d : ℝ), show 0 ≤ (4 : ℝ)^d by positivity]
    have herr : (u d : ℝ) - L d - 2^(d-1) ≤ (2*(r : ℝ)+2)*M d := by
      linarith only [hub]
    calc
      _ ≤ (2*(r : ℝ)+2)*M d * Real.sqrt d :=
        mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg _)
      _ = (2*(r : ℝ)+2)*(M d * Real.sqrt d) := mul_assoc _ _ _
      _ ≤ (2*(r : ℝ)+2)*(2 * (2 : ℝ)^d) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ 10*((r : ℝ)+1)*2^d := by
        linarith only [show 0 ≤ ((r : ℝ)+1)*2^d by positivity]


end OrderCover
