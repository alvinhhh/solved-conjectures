import Qutrit

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit

private theorem det_formula (a b c w p q : ℂ) (h : p = 2 * q) :
    let r := 0 - (w + p * Complex.I)
    let s := 0 - (w - p * Complex.I)
    let t := 0 - (w + q * Complex.I)
    let z := 0 - (w - q * Complex.I)
    a*b*c - a*r*s - r*s*c + r*r*z + t*s*s - t*b*z =
      a*b*c - (a+c)*(w^2+p^2) - b*(w^2+q^2) - 2*w^3 := by
  have sq_diff (y : ℂ) : w^2 + y^2 = w^2 - (y * Complex.I)^2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  dsimp only
  rw [sq_diff p, sq_diff q, h]
  ring

theorem eval_mat (u v x : ℝ) :
    (mat u v).charpoly.eval (x : ℂ) = (poly u v x : ℂ) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [poly, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  exact det_formula ((x : ℂ) - (1/6 - (u : ℂ)/24)) ((x : ℂ) - (1/3 + (u : ℂ)/24))
    ((x : ℂ) - 1/2) ((v : ℂ)/144) ((u : ℂ)/24) ((u : ℂ)/48) (by ring)

theorem poly_continuous (u v : ℝ) : Continuous (poly u v) := by
  unfold poly
  fun_prop

end Qutrit
