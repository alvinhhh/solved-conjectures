import BinShape
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

namespace BinSecond

open BinShape
open scoped Topology

variable {s t n : ℝ}

theorem denom (hs : 0 < s) (ht : 0 < t) (hn : s < n) : 1 + u s t n ≠ 0 :=
  (add_pos zero_lt_one (mul_pos (div_pos hs (hs.trans hn))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)))).ne'

theorem du (s t : ℝ) (hn : n ≠ 0) : HasDerivAt (u s t) (-u s t n / n) n := by
  refine (((hasDerivAt_const n s).fun_div (hasDerivAt_id' n) hn).mul_const
    (Real.exp t - 1)).congr_deriv ?_
  unfold u
  field_simp
  ring

theorem dell (hs : 0 < s) (ht : 0 < t) (hn : s < n) :
    HasDerivAt (ell s t) (-(w s t n ^ 2) / n) n := by
  have hn0 := (hs.trans hn).ne'
  have hd := denom hs ht hn
  have hu := du s t hn0
  have hv := hu.const_add 1
  refine ((hv.log hd).sub (hu.fun_div hv hd)).congr_deriv ?_
  unfold w
  field_simp
  ring

theorem df (hs : 0 < s) (ht : 0 < t) (hn : s < n) :
    HasDerivAt (f s t) (f s t n * (ell s t n - t)) n := by
  have hn0 := (hs.trans hn).ne'
  have hd := denom hs ht hn
  have hl := ((du s t hn0).const_add 1).log hd
  have hi := hasDerivAt_id' n
  have de : HasDerivAt (fun x => -x * t + x * Real.log (1 + u s t x))
      (ell s t n - t) n := by
    refine ((hi.neg.mul_const t).add (hi.mul hl)).congr_deriv ?_
    unfold ell w
    field_simp
    ring
  exact de.exp

theorem dh (s t n : ℝ) : HasDerivAt (h s t) (h s t n * (-t)) n := by
  have de : HasDerivAt (fun x => -(x-s)*t) (-t) n := by
    refine (((hasDerivAt_id' n).sub_const s).neg.mul_const t).congr_deriv ?_
    ring
  exact de.exp

theorem smooth (hs : 0 < s) (ht : 0 < t) (hn : s < n) :
    DifferentiableAt ℝ (g s t) n :=
  (((df hs ht hn).sub (dh s t n)).fun_div ((hasDerivAt_id' n).sub_const s)
    (sub_ne_zero.mpr hn.ne')).differentiableAt

theorem scaled (hn : s < n) {a da : ℝ → ℝ} {dda : ℝ}
    (ha : ∀ x, s < x → HasDerivAt a (da x) x) (hda : HasDerivAt da dda n) :
    (n-s)^3 * deriv (deriv (fun x => a x / (x-s))) n =
      (n-s)^2 * dda - 2*(n-s)*da n + 2*a n := by
  have he : deriv (fun x => a x / (x-s)) =ᶠ[𝓝 n]
      (fun x => (da x * (x-s) - a x * 1) / (x-s)^2) := by
    exact (eventually_gt_nhds hn).mono fun x hx =>
      ((ha x hx).fun_div ((hasDerivAt_id' x).sub_const s) (sub_ne_zero.mpr hx.ne')).deriv
  have hb := (hasDerivAt_id' n).sub_const s
  have hne := sub_ne_zero.mpr hn.ne'
  have d := ((hda.fun_mul hb).sub ((ha n hn).mul_const 1)).fun_div
    (hb.fun_pow 2) (pow_ne_zero 2 hne)
  rw [he.deriv_eq]
  refine (congrArg (fun q => (n-s)^3 * q) d.deriv).trans ?_
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one, Pi.sub_apply]
  field_simp
  ring

theorem curvature (hs : 0 < s) (ht : 0 < t) (hn : s < n) :
    (n-s)^3 * deriv (deriv (g s t)) n =
      f s t n * (poly ((n-s)*(t-ell s t n)) - (n-s)^2 * w s t n ^ 2/n)
        - h s t n * poly ((n-s)*t) := by
  let a := fun x => f s t x - h s t x
  let da := fun x => f s t x * (ell s t x - t) - h s t x * (-t)
  have ha : ∀ x, s < x → HasDerivAt a (da x) x :=
    fun x hx => (df hs ht hx).sub (dh s t x)
  have hda := ((df hs ht hn).fun_mul ((dell hs ht hn).sub_const t)).sub
    ((dh s t n).mul_const (-t))
  refine (scaled hn (a := a) (da := da) ha hda).trans ?_
  dsimp only [a, da, poly]
  ring

end BinSecond
