import JacobiStructure
import Mathlib.Analysis.Real.Pi.Bounds

/-! A second example with an exact collision at the origin. -/

noncomputable section
open Set

namespace JacobiCritical

theorem mass_formula {t : ℝ} (ht : 0 < t) :
    moment (t^2) 0 = (2 * Real.arctan (1/t)) / t := by
  have eq : t^2 * moment (t^2) 0 = ∫ x in (-1:ℝ)..1, 1 / (1 + (x/t)^2) := by
    unfold moment
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [pow_zero, div_pow]
    have h : 0 < x^2 + t^2 := by positivity
    have h' : 0 < 1 + x^2 / t^2 := by positivity
    field_simp
    ring
  have s := intervalIntegral.integral_comp_div (a := (-1:ℝ)) (b := 1)
    (fun z : ℝ => 1 / (1 + z^2)) ht.ne'
  rw [s, smul_eq_mul, integral_one_div_one_add_sq, neg_div, Real.arctan_neg] at eq
  apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
  rw [eq]
  field_simp
  ring

private theorem even_cont (j : ℕ) :
    ContinuousOn (fun t : ℝ => moment (t^2) (2*j)) (Ioi (0:ℝ)) := by
  have nz : ∀ t ∈ Ioi (0:ℝ), t ≠ 0 := fun t ht => (show 0 < t from ht).ne'
  induction j with
  | zero =>
    have ha : ContinuousOn (fun t : ℝ => Real.arctan (1/t)) (Ioi 0) :=
      Real.continuous_arctan.comp_continuousOn (continuousOn_const.div continuousOn_id nz)
    exact ((continuousOn_const.mul ha).div continuousOn_id nz).congr
      fun _ ht => mass_formula ht
  | succ j ih =>
    let I := ((1:ℝ) ^ (2*j+1) - (-1:ℝ) ^ (2*j+1)) / (((2*j:ℕ):ℝ)+1)
    have aux : ContinuousOn (fun t : ℝ => I - t^2 * moment (t^2) (2*j)) (Ioi 0) :=
      continuousOn_const.sub ((continuousOn_id.pow 2).mul ih)
    apply aux.congr
    intro t ht
    rw [Nat.mul_succ]
    exact eq_sub_of_add_eq (moment_step (sq_pos_of_pos (show 0 < t from ht)) (2*j))

/-- The only coefficient at which the linear term of the solution vanishes. -/
def boundary : ℝ := 105/572

private theorem positive_at_one : 0 < J7 1 + boundary * J5 1 := by
  have h0 := mass_formula (t := 1) (by norm_num)
  norm_num [Real.arctan_one] at h0
  have h2 := moment_step (b := 1) (by norm_num) 0
  have h4 := moment_step (b := 1) (by norm_num) 2
  have h6 := moment_step (b := 1) (by norm_num) 4
  have h8 := moment_step (b := 1) (by norm_num) 6
  norm_num at h2 h4 h6 h8
  unfold J7 J5 boundary
  linarith only [h0,h2,h4,h6,h8,Real.pi_lt_d6,Real.pi_gt_d6]

theorem collision_parameter :
    ∃ b : ℝ, 1/10000 < b ∧ b < 1 ∧ J7 b + boundary * J5 b = 0 := by
  let F (t : ℝ) := J7 (t^2) + boundary * J5 (t^2)
  have h2 : ContinuousOn (fun t : ℝ => moment (t^2) 2) (Ioi 0) := even_cont 1
  have h4 : ContinuousOn (fun t : ℝ => moment (t^2) 4) (Ioi 0) := even_cont 2
  have h6 : ContinuousOn (fun t : ℝ => moment (t^2) 6) (Ioi 0) := even_cont 3
  have h8 : ContinuousOn (fun t : ℝ => moment (t^2) 8) (Ioi 0) := even_cont 4
  have hc : ContinuousOn F (Ioi 0) := by
    unfold F J7 J5
    exact (((h8.sub (continuousOn_const.mul h6)).add (continuousOn_const.mul h4)).sub
      (continuousOn_const.mul h2)).add
      (continuousOn_const.mul ((h6.sub (continuousOn_const.mul h4)).add
        (continuousOn_const.mul h2)))
  have hl : F (1/100) < 0 := by
    change J7 ((1/100)^2) + boundary * J5 ((1/100)^2) < 0
    rw [show ((1:ℝ)/100)^2 = 1/10000 by norm_num]
    have hb : 0 < (1/10000:ℝ) := by norm_num
    obtain ⟨h5, hm, _⟩ := bounds hb le_rfl
    have h : boundary < mix (1/10000) := lt_trans (by norm_num [boundary]) hm
    linarith only [mul_lt_mul_of_pos_right h h5, constraint hb le_rfl]
  have hr : 0 < F 1 := by simpa only [F, one_pow] using positive_at_one
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (by norm_num : (1/100:ℝ) ≤ 1)
    (hc.mono fun x hx => show 0 < x from lt_of_lt_of_le (by norm_num) hx.1)
    (show (0:ℝ) ∈ Ioo (F (1/100)) (F 1) from ⟨hl,hr⟩)
  exact ⟨t^2, by nlinarith [ht.1], by nlinarith [ht.1, ht.2], he⟩

#print axioms mass_formula
#print axioms boundary
#print axioms collision_parameter

end JacobiCritical

end

/-! Two failures of the proposed extension of Theorem 5.1 for n = 7 and m = 2. -/

noncomputable section
open Polynomial

namespace JacobiCritical

/-- Imposing an arbitrary complex zero does not affect the critical polynomial. -/
def normalized (q : ℝ[X]) (z : ℂ) : ℂ[X] :=
  q.map Complex.ofRealHom - C ((q.map Complex.ofRealHom).eval z)

theorem normalization (q : ℝ[X]) (z : ℂ) :
    (normalized q z).IsRoot z ∧ derivative (normalized q z) = critical q := by
  simp [normalized, IsRoot, critical]

theorem imaginary_pair {b : ℝ} (hb : 0 < b) (hu : b ≤ 1/10000) (d : ℝ) :
    Admissible b (P (mix b)) (Q (mix b) d) ∧ Pattern (Q (mix b) d) ∧
      ∀ z : ℂ, ∃ ξ : ℂ, (derivative (normalized (Q (mix b) d) z)).IsRoot ξ ∧ ξ.im ≠ 0 := by
  obtain ⟨_,hl,hr⟩ := bounds hb hu
  have h := root_pattern hl hr d
  refine ⟨admissible hb (constraint hb hu) d, h, fun z => ?_⟩
  rw [(normalization _ z).2]
  exact nonreal h

theorem forced_pattern {b : ℝ} {p q : ℝ[X]} (h : Admissible b p q) (hu : b ≤ 1/10000) :
    p = P (mix b) ∧ Pattern q ∧
      ∀ z : ℂ, ∃ ξ : ℂ, (derivative (normalized q z)).IsRoot ξ ∧ ξ.im ≠ 0 := by
  obtain ⟨ha, hpat, _⟩ := imaginary_pair h.1 hu 0
  obtain ⟨hp,hq⟩ := unique h ha
  have hc : critical q = critical (Q (mix b) 0) := by simp only [critical, hq]
  refine ⟨hp, ?_, fun z => ?_⟩
  · unfold Pattern at hpat ⊢
    rw [hc]
    exact hpat
  · rw [(normalization _ z).2, hc]
    exact nonreal hpat

/-- A concrete counterexample, with the same squared scale as t = 1/10000. -/
theorem interval_conjecture_false :
    ¬ ∀ (b : ℝ) (p q : ℝ[X]), Admissible b p q → q.eval 0 = 0 →
      ∀ z : ℂ, (critical q).IsRoot z → z.im = 0 ∧ z.re ∈ Set.Icc (-1:ℝ) 1 := by
  intro h
  obtain ⟨ha, hpat, _⟩ := imaginary_pair (b := 1/100000000) (by norm_num) (by norm_num) 0
  obtain ⟨z, hz, hn⟩ := nonreal hpat
  exact hn (h _ _ _ ha (differential_degree _ 0).2.2 z hz).1

theorem double_zero (d : ℝ) : (critical (Q boundary d)).rootMultiplicity 0 = 2 := by
  let g : ℝ[X] := C 7 * X^4 + C (-105/13+28/3*boundary)*X^2 +
    C (315/143-56/9*boundary)
  have h : ¬g.IsRoot 0 := by norm_num [IsRoot, g, boundary]
  have hn : g ≠ 0 := by
    intro e
    exact h (by rw [e]; simp [IsRoot])
  have he : derivative (Q boundary d) = g * (X - C 0)^2 := by
    apply Polynomial.funext
    intro x
    rw [critical_equation]
    norm_num [cubic, g, boundary]
    ring
  have eq := eq_rootMultiplicity_map (p := derivative (Q boundary d))
    Complex.ofRealHom.injective 0
  rw [map_zero] at eq
  rw [critical, ← eq, he, rootMultiplicity_mul_X_sub_C_pow hn, rootMultiplicity_eq_zero h]

/-- A simultaneous collision with a zero of the ordinary orthogonal polynomial. -/
theorem multiplicity_example :
    ∃ b : ℝ, 1/10000 < b ∧ b < 1 ∧
      ∀ d : ℝ, Admissible b (P boundary) (Q boundary d) ∧ (P boundary).IsRoot 0 ∧
        (critical (Q boundary d)).rootMultiplicity 0 = 2 := by
  obtain ⟨b,hl,hu,he⟩ := collision_parameter
  exact ⟨b, hl, hu, fun d => ⟨admissible (by linarith : 0 < b) he d,
    by simp [IsRoot, P], double_zero d⟩⟩

#print axioms normalized
#print axioms normalization
#print axioms imaginary_pair
#print axioms forced_pattern
#print axioms interval_conjecture_false
#print axioms double_zero
#print axioms multiplicity_example

end JacobiCritical

end
