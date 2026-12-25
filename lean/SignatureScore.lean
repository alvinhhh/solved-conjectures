import SignatureCounts
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace LifeSignature

/-- Six terms i * choose 6 i * p_i * (1-u)^(i-1) * u^(7-i), with p_i counted out of 720. -/
def phi (w : System) (u : ℝ) : ℝ :=
  (6 * (mass w 1 : ℝ) * u^6 + 30 * (mass w 2 : ℝ) * (1-u) * u^5 +
   60 * (mass w 3 : ℝ) * (1-u)^2 * u^4 + 60 * (mass w 4 : ℝ) * (1-u)^3 * u^3 +
   30 * (mass w 5 : ℝ) * (1-u)^4 * u^2 + 6 * (mass w 6 : ℝ) * (1-u)^5 * u) / 720

def score (w : System) (u : ℝ) : ℝ := u * deriv (phi w) u / phi w u

theorem middle_phi : phi middleSys =
    fun u : ℝ => 3*u^3 + 48*u^4 - 105*u^5 + 54*u^6 := by
  have h : mass middleSys 1 = 0 ∧ mass middleSys 2 = 0 ∧
      mass middleSys 3 = 684 ∧ mass middleSys 4 = 36 ∧
      mass middleSys 5 = 0 ∧ mass middleSys 6 = 0 := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := h
  funext u
  unfold phi
  rw [a,b,c,d,e,f]
  push_cast
  ring

theorem middle_score {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    score middleSys u = 3 - 2*u/(1-u) + 18*u/(1+18*u) := by
  have h : HasDerivAt (phi middleSys) (9*u^2 + 192*u^3 - 525*u^4 + 324*u^5) u := by
    rw [middle_phi]
    have g := hasDerivAt_id' u
    convert ((((g.fun_pow 3).const_mul (3 : ℝ)).add ((g.fun_pow 4).const_mul (48 : ℝ))).sub
      ((g.fun_pow 5).const_mul (105 : ℝ))).add ((g.fun_pow 6).const_mul (54 : ℝ)) using 1
    ring
  have hφ : phi middleSys u = 3*u^3*(1-u)^2*(1+18*u) := by
    rw [middle_phi]
    ring
  unfold score
  rw [h.deriv, hφ]
  have hsub : 0 < 1-u := sub_pos.mpr h1
  field_simp
  ring

theorem middle_no_interval (v : ℝ) (hv : 0 < v) :
    ¬ AntitoneOn (score middleSys) (Set.Ioo 0 v) := by
  let x := min v 1 / 50
  have hx : 0 < x := div_pos (lt_min hv zero_lt_one) (by norm_num)
  have h1 : x ≤ 1/50 := by dsimp [x]; linarith [min_le_right v (1:ℝ)]
  have hvx : 2*x < v := by dsimp [x]; linarith [min_le_left v (1:ℝ)]
  intro h
  have he := h (show x ∈ Set.Ioo 0 v from ⟨hx, by linarith⟩)
    (show 2*x ∈ Set.Ioo 0 v from ⟨by linarith, hvx⟩) (by linarith)
  rw [middle_score hx (by linarith),middle_score (show 0 < 2*x by linarith) (by linarith)] at he
  have h2 : 0 < 1-x := by linarith
  have h3 : 0 < 1-2*x := by linarith
  have hg : 0 < 16-162*x-1260*x^2 := by
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h1)]
  field_simp at he
  nlinarith only [he, mul_pos hx hg]

theorem conjecture_c_false :
    ∃ w : System, coherent w = true ∧ support w 3 4 = true ∧
      ¬ ∃ v : ℝ, 0 < v ∧ v < 1 ∧ AntitoneOn (score w) (Set.Ioo 0 v) := by
  refine ⟨middleSys, middle_data.1, middle_data.2.1, ?_⟩
  rintro ⟨v,hv,_,h⟩
  exact middle_no_interval v hv h

#print axioms middle_phi
#print axioms middle_score
#print axioms middle_no_interval
#print axioms conjecture_c_false
end LifeSignature
