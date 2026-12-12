import PowerFib
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Error bounds for the final Fibonacci period and its predecessor. -/
namespace RationalPower

private def E (x y : ℝ) := x^2 + x*y - y^2

private theorem change_sign (x y : ℝ) : E y (y+x) = -E x y := by
  unfold E
  ring

private theorem invariant {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    |E (p m k) (p m (k+1))| ≤ (m:ℝ)^2 := by
  induction k with
  | zero =>
    rw [p_zero, p_one hm, Nat.cast_one]
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    unfold E
    apply abs_le.mpr
    constructor <;> nlinarith
  | succ k ih =>
    rw [p_step, Nat.cast_add, change_sign, abs_neg]
    exact ih

private theorem mixed_bound {φ L P m : ℝ} (hφ : φ^2 = φ+1)
    (hlo : 8/5 < φ) (hhi : φ < 5/3) (he : E P L ≤ m^2) :
    (5-3*φ)*(L*(P-(φ-1)*L)) ≤ m^2/5 := by
  let δ := P-(φ-1)*L
  have hid : δ^2 + (2*φ-1)*(L*δ) = E P L := by
    unfold δ E
    linarith only [congrArg (fun x => x*L^2) hφ]
  have hδ : L*δ ≤ m^2 := by
    by_contra! h
    have hpos := (sq_nonneg m).trans h.le
    have hmul := mul_nonneg (show 0 ≤ 2*φ-2 by linarith only [hlo]) hpos
    linarith only [he, hid, h, hmul, sq_nonneg δ]
  have h₁ := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 5-3*φ by linarith only [hhi])
  have h₂ := mul_le_mul_of_nonneg_right (show 5-3*φ ≤ 1/5 by linarith only [hlo])
    (sq_nonneg m)
  exact h₁.trans (by linarith only [h₂])

private theorem complete_square {φ : ℝ} (hφ : φ^2 = φ+1) (n L P : ℝ) :
    φ/14*n^2 = n*L - 3/2*L^2 - 2*L*P + 3/2*P^2 +
      7*(φ-1)/2 * (L-φ*n/7)^2 + (5-3*φ)*(L*(P-(φ-1)*L)) -
      3/2*(P-(φ-1)*L)^2 := by
  linarith only [congrArg (fun x => x*L^2) hφ, congrArg (fun x => x*n*L) hφ,
    congrArg (fun x => x*n^2) hφ, congrArg (fun x => x*φ*n^2) hφ]

theorem analytic_bound {m r n L P R : ℕ} (hm : 2 ≤ m)
    (hL : L = p m (r+2)) (hP : P = p m (r+1)) (hfit : 3*L ≤ n) (hm2 : m^2 ≤ n)
    (hR : 2*n*L + 3*P^2 + L + P + m ≤ 2*R + 3*L^2 + 4*L*P + m^2)
    {φ : ℝ} (hφ : φ^2 = φ+1) (hlo : 8/5 < φ) (hhi : φ < 5/3)
    (hz : ((L:ℝ) - φ*n/7)^2 ≤ (n:ℝ)/16) : φ/14 * (n:ℝ)^2 ≤ (R:ℝ) + n := by
  have he : E P L ≤ (m:ℝ)^2 := by
    rw [hL, hP]
    exact (abs_le.mp (invariant hm (r+1))).2
  have hmix := mixed_bound hφ hlo hhi he
  have hq := complete_square hφ n L P
  have hround := mul_le_mul_of_nonneg_right
    (show 7*(φ-1)/2 ≤ 7/3 by linarith only [hhi]) (sq_nonneg ((L:ℝ) - φ*n/7))
  have hcount : 2*(n:ℝ)*L + 3*(P:ℝ)^2 + L + P + m ≤ 2*(R:ℝ) +
      3*(L:ℝ)^2 + 4*(L:ℝ)*P + (m:ℝ)^2 := by exact_mod_cast hR
  have hsize : (m:ℝ)^2 ≤ n := by exact_mod_cast hm2
  have hlength : 3*(L:ℝ) ≤ n := by exact_mod_cast hfit
  linarith only [hmix, hq, hround, hz, hcount, hsize, hlength,
    sq_nonneg ((P:ℝ)-(φ-1)*L), Nat.cast_nonneg (α := ℝ) L,
    Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) m]

end RationalPower
