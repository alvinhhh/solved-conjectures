import BinPositive
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open BinShape MeasureTheory

namespace BinConvex

theorem second {s t n : ℝ} (hs : 0 < s) (ht : 0 < t) (hn : s < n) (h1 : 1 ≤ n) :
    0 < g s t n - 2 * g s t (n+1) + g s t (n+2) := by
  have hc : StrictConvexOn ℝ (Set.Icc n (n+2)) (g s t) :=
    strictConvexOn_of_deriv2_pos' (convex_Icc n (n+2))
      (fun _ hx => (BinSecond.smooth hs ht (hn.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun _ hx => BinPositive.pos hs ht (hn.trans_le hx.1) (h1.trans hx.1))
  have hle : n < n+2 := by linarith
  have mid := hc.2 (Set.left_mem_Icc.mpr hle.le) (Set.right_mem_Icc.mpr hle.le)
    hle.ne (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at mid
  rw [show 1/2*n + 1/2*(n+2) = n+1 by ring] at mid
  linarith

/-- Transfer the strict inequality to an integral representation at integer arguments.
The domain of integration can be the open rectangle with density 1/t². -/
theorem strict {α : Type*} [MeasurableSpace α] {μ : Measure α} (hm : μ ≠ 0)
    {s t : α → ℝ} {m : ℝ} {D : ℕ → ℝ}
    (hs : ∀ a, 0 < s a) (hs' : ∀ a, s a < m) (ht : ∀ a, 0 < t a)
    (hi : ∀ n : ℕ, 1 ≤ n → m ≤ n → Integrable (fun a => g (s a) (t a) n) μ)
    (hd : ∀ n : ℕ, 1 ≤ n → m ≤ n → D n = ∫ a, g (s a) (t a) n ∂μ)
    (n : ℕ) (h1 : 1 ≤ n) (hn : m ≤ n) :
    0 < D n - 2 * D (n+1) + D (n+2) := by
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  have h2 : m ≤ ((n+1:ℕ):ℝ) := by push_cast; linarith
  have h3 : m ≤ ((n+2:ℕ):ℝ) := by push_cast; linarith
  have i0 := hi n h1 hn
  have i1 := (hi (n+1) (by omega) h2).const_mul 2
  have i2 := hi (n+2) (by omega) h3
  let d := fun a => g (s a) (t a) n - 2 * g (s a) (t a) (↑(n+1:ℕ)) +
    g (s a) (t a) (↑(n+2:ℕ))
  have id' : Integrable d μ := (i0.sub i1).add i2
  have hp (a : α) : 0 < d a := by
    unfold d
    push_cast
    exact second (hs a) (ht a) ((hs' a).trans_le hn) h1'
  have supp : Function.support d = Set.univ := by
    ext1 a
    simp only [Function.mem_support, ne_eq, (hp a).ne', not_false_eq_true, Set.mem_univ]
  have heq : D n - 2 * D (n+1) + D (n+2) = ∫ a, d a ∂μ := by
    have isub : Integrable (fun a => g (s a) (t a) n -
        2 * g (s a) (t a) (↑(n+1:ℕ))) μ := i0.sub i1
    unfold d
    rw [hd n h1 hn, hd (n+1) (by omega) h2, hd (n+2) (by omega) h3,
      integral_add isub i2, integral_sub i0 i1, integral_const_mul]
  rw [heq, integral_pos_iff_support_of_nonneg (fun a => (hp a).le) id', supp]
  exact Measure.measure_univ_pos.mpr hm

end BinConvex
