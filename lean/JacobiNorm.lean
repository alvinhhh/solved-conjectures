import JacobiStructure
import Mathlib.Tactic.LinearCombination

/-! Strict dependence of the degree-seven mixing coefficient on the squared scale. -/

noncomputable section
open Polynomial Set MeasureTheory

namespace JacobiCritical

private def lowerPoly : ℝ[X] := X^5 + C (-10/9)*X^3 + C (5/21)*X

private theorem lower_norm {b : ℝ} (hb : 0 < b) :
    (∫ x, lowerPoly.eval x ^ 2 ∂weight b) = (b^2 + 10/9*b + 5/21) * J5 b := by
  let f (k : ℕ) := fun x : ℝ => x^k / (x^2+b)
  have h (k : ℕ) : IntervalIntegrable (f k) volume (-1 : ℝ) 1 :=
    integrable_monomial hb k _ _
  have h8 := (h 8).const_mul (-20/9)
  have h6 := (h 6).const_mul (100/81 + 10/21)
  have h4 := (h 4).const_mul (-100/189)
  have h2 := (h 2).const_mul (25/441)
  calc
    _ = moment b 10 + (-20/9)*moment b 8 + (100/81 + 10/21)*moment b 6 +
          (-100/189)*moment b 4 + (25/441)*moment b 2 := by
      rw [integrate hb]
      unfold moment
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (h 10) h8,
        ← intervalIntegral.integral_add ((h 10).add h8) h6,
        ← intervalIntegral.integral_add (((h 10).add h8).add h6) h4,
        ← intervalIntegral.integral_add ((((h 10).add h8).add h6).add h4) h2]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [lowerPoly, eval_add, eval_pow, eval_mul, eval_C, eval_X, f]
      ring
    _ = _ := by
      have e8 := moment_step hb 8
      have e6 := moment_step hb 6
      have e4 := moment_step hb 4
      have e2 := moment_step hb 2
      norm_num at e8 e6 e4 e2
      unfold J5
      linear_combination e8 - (b + 20/9) * e6 + (5/21 + 10/9*(b+10/9)) * e4 -
        (b+10/9)*5/21 * e2

theorem J5_pos {b : ℝ} (hb : 0 < b) : 0 < J5 b := by
  have hn : lowerPoly ≠ 0 := by
    intro h
    have e := congrArg (fun q : ℝ[X] => q.eval 1) h
    norm_num [lowerPoly] at e
  have h := square_positive hb hn
  rw [lower_norm hb] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem mix_eq {b : ℝ} (hb : 0 < b) : J7 b + mix b * J5 b = 0 := by
  rw [mix, div_mul_cancel₀ _ (J5_pos hb).ne', add_neg_cancel]

theorem mix_admissible {b : ℝ} (hb : 0 < b) (d : ℝ) :
    Admissible b (P (mix b)) (Q (mix b) d) := admissible hb (mix_eq hb) d

private theorem bare_product (c : ℝ) :
    (∫ x in (-1:ℝ)..1, (P c).eval x * x^5) = (128/43659 : ℝ)*c := by
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => x^k) volume (-1 : ℝ) 1 :=
    (continuous_id.pow k).intervalIntegrable _ _
  have h10 := (hi 10).const_mul (-21/13+c)
  have h8 := (hi 8).const_mul (105/143-10/9*c)
  have h6 := (hi 6).const_mul (-35/429+5/21*c)
  calc
    _ = ∫ x in (-1:ℝ)..1, x^12 + (-21/13+c) * x^10 +
          (105/143-10/9*c) * x^8 + (-35/429+5/21*c) * x^6 := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [P, eval_add, eval_pow, eval_mul, eval_C, eval_X]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (((hi 12).add h10).add h8) h6,
        intervalIntegral.integral_add ((hi 12).add h10) h8,
        intervalIntegral.integral_add (hi 12) h10, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      norm_num [integral_pow]
      ring

private theorem ortho_mix {b : ℝ} (hb : 0 < b) : Vanishes b (P (mix b)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := mix_admissible hb 0
  exact h

theorem mix_norm {b : ℝ} (hb : 0 < b) :
    (∫ x, (P (mix b)).eval x ^ 2 ∂weight b) = (128/43659 : ℝ) * mix b := by
  let p := P (mix b)
  let r : ℝ[X] := rho b * X^5
  have hr : r.IsMonicOfDegree 7 := by
    unfold r rho
    constructor
    · compute_degree!
    · monicity!
  have hp : p.IsMonicOfDegree 7 := ⟨(ordinary_degree _).2, (ordinary_degree _).1⟩
  have hpr := (ortho_mix hb).lower (IsMonicOfDegree.natDegree_sub_lt (by decide : 7 ≠ 0) hp hr)
  calc
    _ = ∫ x, p.eval x * (p-r).eval x + p.eval x * r.eval x ∂weight b := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      simp only [eval_sub, p]
      ring
    _ = ∫ x, p.eval x * r.eval x ∂weight b := by
      have hi : Integrable (fun x => p.eval x * (p-r).eval x) (weight b) :=
        weight_integrable hb (p.continuous.mul (p-r).continuous)
      have hj : Integrable (fun x => p.eval x * r.eval x) (weight b) :=
        weight_integrable hb (p.continuous.mul r.continuous)
      rw [integral_add hi hj, hpr, zero_add]
    _ = _ := by
      rw [integrate hb, ← bare_product]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [p, r, rho, eval_add, eval_mul, eval_X, eval_C, eval_pow]
      have hx : 0 < x^2 + b := by positivity
      field_simp

theorem mix_pos {b : ℝ} (hb : 0 < b) : 0 < mix b := by
  have e := square_positive hb (ordinary_degree (mix b)).1.ne_zero
  rw [mix_norm hb] at e
  linarith

private theorem minimum {b : ℝ} (hb : 0 < b) (d : ℝ) :
    (∫ x, (P (mix b)).eval x ^ 2 ∂weight b) ≤ ∫ x, (P d).eval x ^ 2 ∂weight b := by
  let p := P (mix b)
  let r := P d
  have hp : p.IsMonicOfDegree 7 := ⟨(ordinary_degree _).2, (ordinary_degree _).1⟩
  have hr : r.IsMonicOfDegree 7 := ⟨(ordinary_degree _).2, (ordinary_degree _).1⟩
  have hpr := (ortho_mix hb).lower (IsMonicOfDegree.natDegree_sub_lt (by decide : 7 ≠ 0) hr hp)
  have h₂ : Integrable (fun x => p.eval x ^ 2) (weight b) := weight_integrable hb (p.continuous.pow 2)
  have h₃ : Integrable (fun x => 2 * (p.eval x * (r-p).eval x)) (weight b) :=
    (weight_integrable hb (p.continuous.mul (r-p).continuous)).const_mul 2
  calc
    _ = ∫ x, p.eval x ^ 2 + 2 * (p.eval x * (r-p).eval x) ∂weight b := by
      rw [integral_add h₂ h₃, integral_const_mul, hpr, mul_zero, add_zero]
    _ ≤ _ := by
      apply integral_mono (h₂.add h₃) (weight_integrable hb (r.continuous.pow 2))
      intro x
      simp only [Pi.add_apply, Pi.pow_apply, eval_sub, r]
      nlinarith [sq_nonneg ((P d).eval x - p.eval x)]

private theorem strict_norm {a b : ℝ} (ha : 0 < a) (hab : a < b) {p : ℝ[X]} (hp : p ≠ 0) :
    (∫ x, p.eval x ^ 2 ∂weight b) < ∫ x, p.eval x ^ 2 ∂weight a := by
  have hb := ha.trans hab
  have hn : ∃ x ∈ Icc (-1:ℝ) 1, p.eval x ≠ 0 := by
    by_contra! he
    exact hp (p.eq_zero_of_infinite_isRoot
      ((Set.Icc_infinite (by norm_num : (-1:ℝ) < 1)).mono fun x hx => he x hx))
  obtain ⟨x,hx,hnx⟩ := hn
  have hc {c : ℝ} (ht : 0 < c) : Continuous (fun t : ℝ => p.eval t ^ 2 / (t^2+c)) :=
    (p.continuous.pow 2).div (by fun_prop) fun _ => by positivity
  rw [integrate hb, integrate ha]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1:ℝ) < 1) (hc hb).continuousOn (hc ha).continuousOn
    (fun t _ => div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith))
    ⟨x,hx,div_lt_div_of_pos_left (sq_pos_of_ne_zero hnx) (by positivity)
      (by linarith)⟩

theorem mix_strict : StrictAntiOn mix (Ioi 0) := by
  intro a ha b hb hab
  have e := (minimum hb (mix a)).trans_lt
    (strict_norm ha hab (ordinary_degree (mix a)).1.ne_zero)
  rw [mix_norm ha, mix_norm hb] at e
  linarith

theorem mix_bounds {b : ℝ} (hb : 0 < b) : 0 < mix b ∧ mix b < 3/10 := by
  refine ⟨mix_pos hb, ?_⟩
  rcases le_or_gt b (1/10000) with hu|hu
  · exact (bounds hb hu).2.2
  · have hz : 0 < (1/10000 : ℝ) := by norm_num
    exact (mix_strict hz hb hu).trans (bounds hz le_rfl).2.2

#print axioms J5_pos
#print axioms mix_eq
#print axioms mix_admissible
#print axioms mix_norm
#print axioms mix_pos
#print axioms mix_strict
#print axioms mix_bounds

end JacobiCritical
