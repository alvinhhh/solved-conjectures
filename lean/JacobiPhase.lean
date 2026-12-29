import JacobiNorm
import JacobiExamples

/-! Classification over all positive quadratic scales in degree seven. -/

noncomputable section
open Polynomial Set

namespace JacobiCritical

def CollisionPattern (q : ℝ[X]) : Prop :=
  ∃ r s : ℝ, 0 < r ∧ r < s ∧ s < 1 ∧
    (critical q).roots = 2 • ({0} : Multiset ℂ) +
      ({(r:ℂ), -(r:ℂ), (s:ℂ), -(s:ℂ)} : Finset ℂ).val

private theorem fixed_squares {c : ℝ} (hl : 0 < c) (hr : c < 3/10) :
    ∃ v w : ℝ, v ∈ Ioo (1/10 : ℝ) (1/2) ∧ w ∈ Ioo (1/2 : ℝ) 1 ∧
      cubic c v = 0 ∧ cubic c w = 0 := by
  have hc : Continuous (cubic c) := by unfold cubic; fun_prop
  have h₁ : 0 < cubic c (1/10) := by unfold cubic; linarith
  have h₂ : cubic c (1/2) < 0 := by unfold cubic; linarith
  have h₃ : 0 < cubic c 1 := by unfold cubic; linarith
  obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' (by norm_num : (1/10:ℝ) ≤ 1/2)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (cubic c (1/2)) (cubic c (1/10)) from ⟨h₂,h₁⟩)
  obtain ⟨w,hw,ew⟩ := intermediate_value_Ioo (by norm_num : (1/2:ℝ) ≤ 1)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (cubic c (1/2)) (cubic c 1) from ⟨h₂,h₃⟩)
  exact ⟨v,w,hv,hw,ev,ew⟩

theorem below_transition {c : ℝ} (hl : boundary < c) (hr : c < 3/10) (d : ℝ) :
    Pattern (Q c d) := by
  unfold boundary at hl
  obtain ⟨v,w,hv,hw,ev,ew⟩ := fixed_squares (show 0 < c by linarith) hr
  have hc : Continuous (cubic c) := by unfold cubic; fun_prop
  have h₀ : cubic c (-1) < 0 := by unfold cubic; linarith
  have h₁ : 0 < cubic c 0 := by unfold cubic; linarith
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 0)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (cubic c (-1)) (cubic c 0) from ⟨h₀,h₁⟩)
  exact negative_square d hu ⟨lt_trans (by norm_num) hv.1,hv.2⟩ hw eu ev ew

theorem above_transition {c : ℝ} (hl : 0 < c) (hr : c < boundary) (d : ℝ) :
    RealPattern (Q c d) := by
  unfold boundary at hr
  obtain ⟨v,w,hv,hw,ev,ew⟩ := fixed_squares hl (show c < 3/10 by linarith)
  have hc : Continuous (cubic c) := by unfold cubic; fun_prop
  have h₀ : cubic c 0 < 0 := by unfold cubic; linarith
  have h₁ : 0 < cubic c (1/10) := by unfold cubic; linarith
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1/10)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (cubic c 0) (cubic c (1/10)) from ⟨h₀,h₁⟩)
  exact positive_squares d hu.1 (hu.2.trans hv.1) (hv.2.trans hw.1) hw.2 eu ev ew

theorem at_transition (d : ℝ) : CollisionPattern (Q boundary d) := by
  obtain ⟨v,w,hv,hw,ev,ew⟩ := fixed_squares (show 0 < boundary by norm_num [boundary])
    (show boundary < 3/10 by norm_num [boundary])
  let r := Real.sqrt v
  let s := Real.sqrt w
  have hvp : 0 < v := lt_trans (by norm_num) hv.1
  have hvw := hv.2.trans hw.1
  have hwp := hvp.trans hvw
  have hr : 0 < r := Real.sqrt_pos.2 hvp
  have hrs : r < s := Real.sqrt_lt_sqrt hvp.le hvw
  have hs : s < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hwp.le hw.2
  refine ⟨r,s,hr,hrs,hs,?_⟩
  let g : ℝ[X] := C 7 * X^4 + C (-105/13+28/3*boundary)*X^2 +
    C (315/143-56/9*boundary)
  let h : ℂ[X] := g.map Complex.ofRealHom
  have he : derivative (Q boundary d) = X^2 * g := by
    apply Polynomial.funext
    intro x
    rw [critical_equation]
    norm_num [cubic, g, boundary]
    ring
  have hc : critical (Q boundary d) = X^2 * h := by
    rw [critical, he, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have hd : h.natDegree = 4 := by
    rw [show h = g.map Complex.ofRealHom from rfl, natDegree_map_eq_of_injective
      Complex.ofRealHom.injective]
    unfold g
    compute_degree!
  have hn : h ≠ 0 := fun e => by rw [e,natDegree_zero] at hd; contradiction
  have pair {t u : ℝ} (ht : 0 < t) (hsq : t^2 = u) (hu : cubic boundary u = 0) :
      h.eval (t:ℂ) = 0 ∧ h.eval (-(t:ℂ)) = 0 := by
    have hpos : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hz : (t:ℂ)^2 = (u:ℂ) := by rw [← Complex.ofReal_pow, hsq]
    have h1 := critical_eval boundary d hz
    have h2 := critical_eval boundary d ((neg_sq (t:ℂ)).trans hz)
    rw [hc, eval_mul, eval_pow, eval_X, hu, Complex.ofReal_zero] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hpos),
      (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (neg_ne_zero.mpr hpos))⟩
  obtain ⟨er,enr⟩ := pair hr (Real.sq_sqrt hvp.le) ev
  obtain ⟨es,ens⟩ := pair (hr.trans hrs) (Real.sq_sqrt hwp.le) ew
  have hcard : ({(r:ℂ),-(r:ℂ),(s:ℂ),-(s:ℂ)} : Finset ℂ).card = 4 := by
    have hrr : (r:ℂ) ≠ -(r:ℂ) := by exact_mod_cast (show r ≠ -r by linarith)
    have hss : (s:ℂ) ≠ -(s:ℂ) := by exact_mod_cast (show s ≠ -s by linarith)
    have hrs' : (r:ℂ) ≠ (s:ℂ) := Complex.ofReal_injective.ne hrs.ne
    have hrs₁ : (r:ℂ) ≠ -(s:ℂ) := by exact_mod_cast (show r ≠ -s by linarith)
    have hrs₂ : -(r:ℂ) ≠ (s:ℂ) := by exact_mod_cast (show -r ≠ s by linarith)
    simp [Finset.card_insert_of_notMem,hrr,hss,hrs',hrs₁,hrs₂]
  rw [hc, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn), roots_X_pow]
  congr 1
  apply roots_eq_of_natDegree_le_card_of_ne_zero _ (by rw [hd,hcard]) hn
  intro ξ hξ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hξ
  rcases hξ with rfl|rfl|rfl|rfl <;> assumption

theorem transition_parameter :
    ∃! B : ℝ, 0 < B ∧ mix B = boundary := by
  obtain ⟨B,hl,_,he⟩ := collision_parameter
  have hb : 0 < B := by linarith
  have hm : mix B = boundary := by
    apply mul_right_cancel₀ (J5_pos hb).ne'
    linarith only [mix_eq hb, he]
  refine ⟨B,⟨hb,hm⟩,?_⟩
  intro x hx
  exact mix_strict.injOn hx.1 hb (hx.2.trans hm.symm)

/-- Root counts include multiplicities in ℂ, and are independent of the additive constant. -/
theorem classification :
    ∃ B : ℝ, 1/10000 < B ∧ B < 1 ∧ mix B = boundary ∧
      ∀ b : ℝ, 0 < b →
        (∃ p q : ℝ[X], Admissible b p q) ∧
        ∀ p q : ℝ[X], Admissible b p q →
          (b < B → Pattern q) ∧ (b = B → CollisionPattern q) ∧
          (B < b → RealPattern q) := by
  obtain ⟨B,hl,hu,he⟩ := collision_parameter
  have hB : 0 < B := by linarith
  have hm : mix B = boundary := by
    apply mul_right_cancel₀ (J5_pos hB).ne'
    linarith only [mix_eq hB, he]
  refine ⟨B,hl,hu,hm,?_⟩
  intro b hb
  have ha := mix_admissible hb 0
  refine ⟨⟨_,_,ha⟩,?_⟩
  intro p q h
  have hq := (unique h ha).2
  have hc : critical q = critical (Q (mix b) 0) := by simp only [critical,hq]
  unfold Pattern CollisionPattern RealPattern
  rw [hc]
  refine ⟨?_,?_,?_⟩
  · intro hl'
    exact below_transition (by rw [← hm]; exact mix_strict hb hB hl') (mix_bounds hb).2 0
  · intro he'
    rw [he',hm]
    exact at_transition 0
  · intro hu'
    exact above_transition (mix_pos hb) (by rw [← hm]; exact mix_strict hB hb hu') 0

#print axioms CollisionPattern
#print axioms below_transition
#print axioms above_transition
#print axioms at_transition
#print axioms transition_parameter
#print axioms classification

end JacobiCritical
