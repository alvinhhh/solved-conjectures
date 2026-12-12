import SSIDefs
import Mathlib.Analysis.Real.Sqrt

namespace SSI

noncomputable def rate (q δ : ℝ) : ℝ := min 1 (Real.sqrt (δ / min q (1-q)))

end SSI

#print axioms SSI.rate
