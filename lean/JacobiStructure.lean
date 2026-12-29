import JacobiMeasure
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Uniqueness of the ordinary polynomial and the derivative in the Jacobi example. -/

noncomputable section
open Polynomial MeasureTheory

namespace JacobiCritical

theorem Vanishes.lower {b : ℝ} {p q : ℝ[X]} (hp : Vanishes b p) (hq : q.natDegree < 7) :
    (∫ x, p.eval x * q.eval x ∂weight b) = 0 := by
  let f (k : ℕ) (x : ℝ) := q.coeff k * (p.eval x * x^k)
  have hi : ∀ k ∈ Finset.range 7, Integrable (f k) (weight b) := by
    intro k hk
    exact (hp k (Finset.mem_range.mp hk)).1.const_mul _
  calc
    _ = ∫ x, ∑ k ∈ Finset.range 7, f k x ∂weight b := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have e := congrArg (fun r : ℝ[X] => r.eval x) (q.as_sum_range_C_mul_X_pow' hq)
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at e
      simp only [e, Finset.mul_sum, f]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by
      rw [integral_finsetSum _ hi]
      apply Finset.sum_eq_zero
      intro k hk
      unfold f
      rw [integral_const_mul, (hp k (Finset.mem_range.mp hk)).2, mul_zero]

theorem ordinary_unique {b : ℝ} (hb : 0 < b) {p r : ℝ[X]}
    (hp : p.IsMonicOfDegree 7) (hr : r.IsMonicOfDegree 7)
    (vp : Vanishes b p) (vr : Vanishes b r) : p = r := by
  have h := IsMonicOfDegree.natDegree_sub_lt (by decide : 7 ≠ 0) hp hr
  by_contra hn
  have pos := square_positive hb (sub_ne_zero.mpr hn)
  have eq : (∫ x, (p-r).eval x ^ 2 ∂weight b) = 0 := by
    calc
      _ = ∫ x, p.eval x * (p-r).eval x - r.eval x * (p-r).eval x ∂weight b := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        simp only [eval_sub]
        ring
      _ = 0 := by
        have hi : Integrable (fun x => p.eval x * (p-r).eval x) (weight b) :=
          weight_integrable hb (p.continuous.mul (p-r).continuous)
        have hj : Integrable (fun x => r.eval x * (p-r).eval x) (weight b) :=
          weight_integrable hb (r.continuous.mul (p-r).continuous)
        rw [integral_sub hi hj, vp.lower h, vr.lower h, sub_zero]
  exact pos.ne' eq

theorem same_derivative {q s : ℝ[X]} (e : jacobi q = jacobi s) :
    derivative q = derivative s := by
  let f : ℝ[X] := (1-X^2) * (derivative q - derivative s)
  have h : derivative f = 0 := by
    rw [show f = (1-X^2) * (derivative q - derivative s) from rfl, mul_sub, map_sub]
    exact sub_eq_zero.mpr e
  have const := eq_C_of_derivative_eq_zero h
  have e₁ : f.eval 1 = 0 := by simp [f]
  rw [const, eval_C] at e₁
  have ef : f = 0 := const.trans (by rw [e₁, map_zero])
  have h₀ : (1-X^2 : ℝ[X]) ≠ 0 := by
    intro he
    have h' := congrArg (fun p : ℝ[X] => p.eval 0) he
    norm_num at h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ef).resolve_left h₀)

theorem unique {b : ℝ} {p q r s : ℝ[X]} (h : Admissible b p q) (h' : Admissible b r s) :
    p = r ∧ derivative q = derivative s := by
  obtain ⟨hb,_,_,_,_,hp,hp',_,_,vp,ep,_⟩ := h
  obtain ⟨_,_,_,_,_,hr,hr',_,_,vr,er,_⟩ := h'
  have e := ordinary_unique hb ⟨hp', hp⟩ ⟨hr', hr⟩ vp vr
  exact ⟨e, same_derivative (by rw [ep,er,e])⟩

#print axioms Vanishes.lower
#print axioms ordinary_unique
#print axioms same_derivative
#print axioms unique

end JacobiCritical

end

/-! Count the complex roots, with their multiplicities. -/

noncomputable section
open Polynomial Set

namespace JacobiCritical

def critical (q : ℝ[X]) : ℂ[X] := (derivative q).map Complex.ofRealHom

private theorem as_poly (c d : ℝ) :
    derivative (Q c d) =
      C 7 * (X^2)^3 + C (-105/13+28/3*c)*(X^2)^2 +
        C (315/143-56/9*c)*X^2 - C (35/429) + C (4/9*c) := by
  apply Polynomial.funext
  intro x
  rw [critical_equation]
  simp only [cubic, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]

theorem critical_eval (c d : ℝ) {z : ℂ} {t : ℝ} (hz : z^2 = (t:ℂ)) :
    (critical (Q c d)).eval z = (cubic c t : ℂ) := by
  change z^2 = Complex.ofRealHom t at hz
  change _ = Complex.ofRealHom (cubic c t)
  rw [critical, as_poly, eval_map]
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, hz, cubic,
    map_add, map_sub, map_mul, map_pow]

theorem critical_degree (c d : ℝ) : (critical (Q c d)).natDegree = 6 := by
  rw [critical, natDegree_map_eq_of_injective Complex.ofRealHom.injective, natDegree_derivative,
    (differential_degree c d).2.1]

private theorem opp {x : ℂ} {u : ℝ} (hx : x^2 = (u:ℂ)) (hu : u ≠ 0) : x ≠ -x := by
  intro h
  have xz : x = 0 := by linear_combination h / 2
  rw [xz, zero_pow (by decide : 2 ≠ 0)] at hx
  exact hu (Complex.ofReal_eq_zero.mp hx.symm)

private theorem sep {x y : ℂ} {u v : ℝ} (hx : x^2 = (u:ℂ)) (hy : y^2 = (v:ℂ))
    (huv : u < v) : x ≠ y ∧ x ≠ -y ∧ -x ≠ y ∧ -x ≠ -y := by
  have h : x^2 ≠ y^2 := by rw [hx, hy]; exact fun e => huv.ne (Complex.ofReal_injective e)
  refine ⟨fun e => h (congrArg (fun t : ℂ => t^2) e), ?_, ?_, ?_⟩
  · intro e
    exact h (by rw [e, neg_sq])
  · intro e
    exact h (by rw [← e, neg_sq])
  · intro e
    exact h (by rw [neg_inj.mp e])

private theorem six_card {x y z : ℂ} {u v w : ℝ} (hx : x^2 = (u:ℂ)) (hy : y^2 = (v:ℂ))
    (hz : z^2 = (w:ℂ)) (hu : u ≠ 0) (hv : 0 < v) (huv : u < v) (hvw : v < w) :
    ({x,-x,y,-y,z,-z} : Finset ℂ).card = 6 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sep hx hy huv
  obtain ⟨h₅,h₆,h₇,h₈⟩ := sep hx hz (huv.trans hvw)
  obtain ⟨h₉,h₁₀,h₁₁,h₁₂⟩ := sep hy hz hvw
  have hxx := opp hx hu
  have hyy := opp hy hv.ne'
  have hzz := opp hz (hv.trans hvw).ne'
  simp [Finset.card_insert_of_notMem, hxx, hyy, hzz, h₁, h₂, h₃, h₄, h₅, h₆,
    h₇, h₈, h₉, h₁₀, h₁₁, h₁₂]

private theorem paired (c d : ℝ) {x : ℂ} {u : ℝ} (hx : x^2 = (u:ℂ)) (he : cubic c u = 0) :
    (critical (Q c d)).eval x = 0 ∧ (critical (Q c d)).eval (-x) = 0 := by
  rw [critical_eval c d hx, critical_eval c d ((neg_sq x).trans hx), he, Complex.ofReal_zero]
  exact ⟨rfl,rfl⟩

/-- Exactly one pure imaginary pair and two real pairs, with multiplicities recorded. -/
def Pattern (q : ℝ[X]) : Prop :=
  ∃ a r s : ℝ, 0 < a ∧ 0 < r ∧ r < s ∧ s < 1 ∧
    (critical q).roots =
      ({Complex.I * (a:ℂ), -(Complex.I * (a:ℂ)), (r:ℂ), -(r:ℂ), (s:ℂ), -(s:ℂ)} :
        Finset ℂ).val

private theorem six_roots (c d : ℝ) {x y z : ℂ} {u v w : ℝ}
    (hx : x^2 = (u:ℂ)) (hy : y^2 = (v:ℂ)) (hz : z^2 = (w:ℂ))
    (hu : u ≠ 0) (hv : 0 < v) (huv : u < v) (hvw : v < w)
    (eu : cubic c u = 0) (ev : cubic c v = 0) (ew : cubic c w = 0) :
    (critical (Q c d)).roots = ({x,-x,y,-y,z,-z} : Finset ℂ).val := by
  apply roots_eq_of_natDegree_le_card_of_ne_zero
  · intro ξ hξ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hξ
    obtain ⟨ex,ex'⟩ := paired c d hx eu
    obtain ⟨ey,ey'⟩ := paired c d hy ev
    obtain ⟨ez,ez'⟩ := paired c d hz ew
    rcases hξ with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · rw [critical_degree, six_card hx hy hz hu hv huv hvw]
  · intro e
    have h := critical_degree c d
    rw [e, natDegree_zero] at h
    contradiction

theorem negative_square {c u v w : ℝ} (d : ℝ)
    (hu : u ∈ Ioo (-1 : ℝ) 0) (hv : v ∈ Ioo (0:ℝ) (1/2)) (hw : w ∈ Ioo (1/2 : ℝ) 1)
    (eu : cubic c u = 0) (ev : cubic c v = 0) (ew : cubic c w = 0) :
    Pattern (Q c d) := by
  let a := Real.sqrt (-u)
  let r := Real.sqrt v
  let s := Real.sqrt w
  let x : ℂ := Complex.I * (a:ℂ)
  let y : ℂ := r
  let z : ℂ := s
  have vw := hv.2.trans hw.1
  have hx : x^2 = (u:ℂ) := by
    rw [show x = Complex.I * (Real.sqrt (-u):ℂ) from rfl, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hu.2.le), Complex.ofReal_neg]
    ring
  have hy : y^2 = (v:ℂ) := by
    rw [show y = (Real.sqrt v:ℂ) from rfl, ← Complex.ofReal_pow, Real.sq_sqrt hv.1.le]
  have hz : z^2 = (w:ℂ) := by
    rw [show z = (Real.sqrt w:ℂ) from rfl, ← Complex.ofReal_pow,
      Real.sq_sqrt (hv.1.trans vw).le]
  refine ⟨a, r, s, Real.sqrt_pos.2 (neg_pos.mpr hu.2), Real.sqrt_pos.2 hv.1,
    Real.sqrt_lt_sqrt hv.1.le vw, ?_, ?_⟩
  · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (hv.1.trans vw).le hw.2
  · change (critical (Q c d)).roots = ({x,-x,y,-y,z,-z} : Finset ℂ).val
    exact six_roots c d hx hy hz hu.2.ne hv.1 (hu.2.trans hv.1) vw eu ev ew

theorem root_pattern {c : ℝ} (hl : 1/5 < c) (hr : c < 3/10) (d : ℝ) :
    Pattern (Q c d) := by
  obtain ⟨u,v,w,hu,hv,hw,eu,ev,ew⟩ := three_squares hl hr
  exact negative_square d hu hv hw eu ev ew

/-- Six distinct real roots in the open interval, specified in opposite pairs. -/
def RealPattern (q : ℝ[X]) : Prop :=
  ∃ a r s : ℝ, 0 < a ∧ a < r ∧ r < s ∧ s < 1 ∧
    (critical q).roots =
      ({(a:ℂ), -(a:ℂ), (r:ℂ), -(r:ℂ), (s:ℂ), -(s:ℂ)} : Finset ℂ).val

theorem positive_squares {c u v w : ℝ} (d : ℝ)
    (hu : 0 < u) (huv : u < v) (hvw : v < w) (hw : w < 1)
    (eu : cubic c u = 0) (ev : cubic c v = 0) (ew : cubic c w = 0) :
    RealPattern (Q c d) := by
  have hv := hu.trans huv
  have hp := hv.trans hvw
  refine ⟨Real.sqrt u, Real.sqrt v, Real.sqrt w, Real.sqrt_pos.2 hu,
    Real.sqrt_lt_sqrt hu.le huv, Real.sqrt_lt_sqrt hv.le hvw, ?_, ?_⟩
  · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hp.le hw
  · have hs {t : ℝ} (ht : 0 < t) : (Real.sqrt t : ℂ)^2 = (t:ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]
    exact six_roots c d (hs hu) (hs hv) (hs hp) hu.ne' hv huv hvw eu ev ew

theorem nonreal {q : ℝ[X]} (h : Pattern q) :
    ∃ z : ℂ, (critical q).IsRoot z ∧ z.im ≠ 0 := by
  obtain ⟨a,r,s,ha,_,_,_,he⟩ := h
  refine ⟨Complex.I * a, ?_, ?_⟩
  · apply isRoot_of_mem_roots
    rw [he]
    simp
  · simpa using ha.ne'

#print axioms critical
#print axioms critical_eval
#print axioms critical_degree
#print axioms Pattern
#print axioms negative_square
#print axioms root_pattern
#print axioms RealPattern
#print axioms positive_squares
#print axioms nonreal

end JacobiCritical

end
