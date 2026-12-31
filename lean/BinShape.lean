import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BinShape

noncomputable def u (s t n : ℝ) := s/n * (Real.exp t - 1)
noncomputable def w (s t n : ℝ) := u s t n / (1 + u s t n)
noncomputable def ell (s t n : ℝ) := Real.log (1 + u s t n) - w s t n
noncomputable def f (s t n : ℝ) := Real.exp (-n*t+n*Real.log (1+u s t n))
noncomputable def h (s t n : ℝ) := Real.exp (-(n-s)*t)
noncomputable def g (s t n : ℝ) := (f s t n - h s t n) / (n-s)
noncomputable def poly (x : ℝ) := x^2 + 2*x + 2

end BinShape
