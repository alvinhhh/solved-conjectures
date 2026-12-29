import JacobiPhase
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Classify strict interlacing, including the order of all seven ordinary zeros. -/

noncomputable section
open Polynomial Set

namespace JacobiCritical

/-- The symmetric alternation, stated as complete root multisets. -/
def Interlaces (p q : ℝ[X]) : Prop :=
  ∃ a t r u s v : ℝ,
    0 < a ∧ a < t ∧ t < r ∧ r < u ∧ u < s ∧ s < v ∧ v < 1 ∧
    p.roots = ({v,-v,u,-u,t,-t,0} : Finset ℝ).val ∧
    (critical q).roots =
      ({(a:ℂ), -(a:ℂ), (r:ℂ), -(r:ℂ), (s:ℂ), -(s:ℂ)} : Finset ℂ).val

private theorem two_more {x : ℝ} {S : Finset ℝ} (hx : 0 < x)
    (hs : ∀ y ∈ S, -x < y ∧ y < x) :
    (insert x (insert (-x) S)).card = S.card + 1 + 1 := by
  have h₁ : -x ∉ S := fun h => (lt_irrefl _ (hs (-x) h).1)
  have h₂ : x ∉ insert (-x) S := by
    rw [Finset.mem_insert]
    rintro (e | h)
    · linarith
    · exact lt_irrefl _ (hs x h).2
  rw [Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁]

private theorem ordinary_roots {c t u v : ℝ} (ht : 0 < t) (hu : t < u) (hv : u < v)
    (et : (P c).eval t = 0) (eu : (P c).eval u = 0) (ev : (P c).eval v = 0) :
    (P c).roots = ({v,-v,u,-u,t,-t,0} : Finset ℝ).val := by
  have symm {y : ℝ} (e : (P c).eval y = 0) : (P c).eval (-y) = 0 := by
    calc
      _ = -(P c).eval y := by simp only [P,eval_add,eval_mul,eval_C,eval_X,eval_pow]; ring
      _ = 0 := by rw [e,neg_zero]
  apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ (ordinary_degree c).1.ne_zero
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    have ht' := symm et
    have hu' := symm eu
    have hv' := symm ev
    have h₀ : (P c).eval 0 = 0 := by simp [P]
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · have h₁ : ∀ y ∈ ({0} : Finset ℝ), -t < y ∧ y < t := by
      simpa using And.intro (neg_neg_of_pos ht) ht
    have h₂ : ∀ y ∈ ({t,-t,0} : Finset ℝ), -u < y ∧ y < u := by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> constructor <;> linarith
    have h₃ : ∀ y ∈ ({u,-u,t,-t,0} : Finset ℝ), -v < y ∧ y < v := by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl <;> constructor <;> linarith
    rw [(ordinary_degree c).2, two_more ((ht.trans hu).trans hv) h₃, two_more (ht.trans hu) h₂,
      two_more ht h₁, Finset.card_singleton]

theorem interlaces_of_real {b : ℝ} {p q : ℝ[X]} (h : Admissible b p q) (hp : RealPattern q) :
    Interlaces p q := by
  obtain ⟨a,r,s,ha,har,hrs,hs,e⟩ := hp
  let f := (1-X^2) * derivative q
  have step {x y : ℝ} (hlt : x < y) (ex : f.eval x = 0) (ey : f.eval y = 0) :
      ∃ z ∈ Ioo x y, p.eval z = 0 := by
    obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_zero (f' := fun z => (derivative f).eval z)
      hlt f.continuous.continuousOn (ex.trans ey.symm) (fun z _ => f.hasDerivAt z)
    refine ⟨z,hz,?_⟩
    have eq : derivative f = C (-56) * p := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,he,_⟩ := h
      exact he
    rw [eq, eval_mul, eval_C] at ez
    exact (mul_eq_zero.mp ez).resolve_left (by norm_num)
  have vanish {x : ℝ} (hx : (x:ℂ) ∈ (critical q).roots) : f.eval x = 0 := by
    have hz : (derivative q).IsRoot x := (isRoot_map_iff Complex.ofRealHom.injective).mp
      (isRoot_of_mem_roots hx)
    rw [show f = (1-X^2) * derivative q from rfl, eval_mul, show (derivative q).eval x = 0 from hz,
      mul_zero]
  have ea : f.eval a = 0 := vanish (by rw [e]; simp)
  have er : f.eval r = 0 := vanish (by rw [e]; simp)
  have es : f.eval s = 0 := vanish (by rw [e]; simp)
  obtain ⟨t,ht,et⟩ := step har ea er
  obtain ⟨u,hu,eu⟩ := step hrs er es
  obtain ⟨v,hv,ev⟩ := step hs es (by simp [f])
  refine ⟨a,t,r,u,s,v,ha,ht.1,ht.2,hu.1,hu.2,hv.1,hv.2,?_,e⟩
  have ep := (unique h (mix_admissible h.1 0)).1
  rw [ep] at et eu ev ⊢
  exact ordinary_roots (ha.trans ht.1) (ht.2.trans hu.1) (hu.2.trans hv.1) et eu ev

theorem interlacing_iff {b : ℝ} {p q : ℝ[X]} (h : Admissible b p q) :
    Interlaces p q ↔ mix b < boundary := by
  obtain ⟨B,hB,_,eB,H⟩ := classification
  have h₀ : 0 < B := by linarith
  obtain ⟨lt,eq,gt⟩ := (H b h.1).2 p q h
  constructor
  · rintro ⟨a,t,r,u,s,v,ha,hat,htr,hru,hus,hsv,_,_,er⟩
    have hreal {z : ℂ} (hz : z ∈ (critical q).roots) : z.im = 0 := by
      rw [er] at hz
      simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    rcases lt_trichotomy b B with hl | he | hr
    · obtain ⟨c,i,j,hc,_,_,_,ep⟩ := lt hl
      have hi := hreal (z := Complex.I * (c:ℂ)) (by rw [ep]; simp)
      exact False.elim (hc.ne' (by simpa using hi))
    · obtain ⟨i,j,_,_,_,ep⟩ := eq he
      have hz : (0:ℂ) ∈ (critical q).roots := by rw [ep]; simp [two_smul]
      have hr₀ : 0 < r := (ha.trans hat).trans htr
      have hs₀ : 0 < s := (hr₀.trans hru).trans hus
      rw [er] at hz
      simp [ha.ne',hr₀.ne',hs₀.ne'] at hz
      rcases hz with e | e | e
      · exact False.elim (ha.ne' (Complex.ofReal_eq_zero.mp e.symm))
      · exact False.elim (hr₀.ne' (Complex.ofReal_eq_zero.mp e.symm))
      · exact False.elim (hs₀.ne' (Complex.ofReal_eq_zero.mp e.symm))
    · rw [← eB]
      exact mix_strict h₀ h.1 hr
  · intro hm
    apply interlaces_of_real h
    apply gt
    by_contra! hle
    have hge := mix_strict.antitoneOn h.1 h₀ hle
    linarith

#print axioms Interlaces
#print axioms interlaces_of_real
#print axioms interlacing_iff

end JacobiCritical
