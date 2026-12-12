import SplineModel
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace SplineBounds

open Set Polynomial

theorem lift_eq {F : ℝ → ℝ} (hF : Geometry F) (p : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ I) : lift F p (F t) = p t := by
  exact congrArg p (hF.mono.injOn.leftInvOn_invFunOn ht)

private theorem reference_mem {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2)
    (i : Fin 4) : reference a i ∈ I := by
  fin_cases i <;> norm_num [reference, I] <;> constructor <;> linarith

private theorem reference_strictMono {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) :
    StrictMono (reference a) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [reference] <;> linarith

theorem ordered_nodes {F : ℝ → ℝ} (hF : Geometry F) {a : ℝ}
    (ha : 0 < a) (hb : a < 1 / 2) :
    nodes F a 0 = 0 ∧ nodes F a 3 = 1 ∧ StrictMono (nodes F a) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [nodes, reference] using hF.zero
  · simpa [nodes, reference] using hF.one
  · intro i j hij
    exact hF.mono (reference_mem ha hb i) (reference_mem ha hb j)
      (reference_strictMono ha hb hij)

private theorem polynomial_representation {p : ℝ → ℝ} (hp : Cubic p) :
    ∃ P : Polynomial ℝ, P.degree < 4 ∧ ∀ t ∈ I, p t = P.eval t := by
  rcases hp with ⟨a, b, c, d, hp⟩
  refine ⟨C d * X ^ 3 + C c * X ^ 2 + C b * X + C a,
    Polynomial.degree_cubic_lt, ?_⟩
  intro t ht
  rw [hp t ht]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, poly]
  ring

private theorem polynomial_cubic (P : Polynomial ℝ) (hP : P.degree < 4) :
    Cubic (fun t => P.eval t) := by
  have hn : P.natDegree < 4 := by
    by_cases hzero : P = 0
    · simp [hzero]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hP
  refine ⟨P.coeff 0, P.coeff 1, P.coeff 2, P.coeff 3, ?_⟩
  intro t _ht
  change P.eval t = _
  rw [Polynomial.eval_eq_sum_range' hn]
  simp [Finset.sum_range_succ, poly]

private theorem space_lift_polynomial {F : ℝ → ℝ} (hF : Geometry F)
    (P : Polynomial ℝ) (hP : P.degree < 4) :
    Space F (lift F (fun t => P.eval t)) := by
  rcases polynomial_cubic P hP with ⟨a, b, c, d, hp⟩
  change Cubic ((lift F (fun t => P.eval t)) ∘ F)
  refine ⟨a, b, c, d, ?_⟩
  intro t ht
  change lift F (fun t => P.eval t) (F t) = poly a b c d t
  rw [lift_eq hF _ ht]
  exact hp t ht

theorem unisolvent {F : ℝ → ℝ} (hF : Geometry F) {a : ℝ}
    (ha : 0 < a) (hb : a < 1 / 2) : Unisolvent F (nodes F a) := by
  classical
  have hr : Set.InjOn (reference a) (Finset.univ : Finset (Fin 4)) :=
    (reference_strictMono ha hb).injective.injOn
  intro y
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ (reference a) y
  have hP : P.degree < 4 := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, P] using
      (Lagrange.degree_interpolate_lt y hr)
  let f : ℝ → ℝ := lift F (fun t => P.eval t)
  refine ⟨f, space_lift_polynomial hF P hP, ?_, ?_⟩
  · intro i
    change lift F (fun t => P.eval t) (F (reference a i)) = y i
    rw [lift_eq hF _ (reference_mem ha hb i)]
    exact Lagrange.eval_interpolate_at_node y hr (Finset.mem_univ i)
  · intro g hg hgy
    rcases polynomial_representation hg with ⟨Q, hQ, hQeval⟩
    have hQdegree : Q.degree < (Finset.univ : Finset (Fin 4)).card := by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using hQ
    have hQP : Q = P := by
      apply Lagrange.eq_interpolate_of_eval_eq y hr hQdegree
      intro i _hi
      calc
        Q.eval (reference a i) = g (F (reference a i)) :=
          (hQeval (reference a i) (reference_mem ha hb i)).symm
        _ = y i := hgy i
    intro z hz
    rcases hF.onto hz with ⟨t, ht, rfl⟩
    change g (F t) = lift F (fun t => P.eval t) (F t)
    rw [lift_eq hF _ ht]
    calc
      g (F t) = Q.eval t := hQeval t ht
      _ = P.eval t := by rw [hQP]

theorem exact_unique {F : ℝ → ℝ} {x w v : Four} (hu : Unisolvent F x)
    (hw : Exact F x w) (hv : Exact F x v) : v = w := by
  classical
  funext i
  obtain ⟨f, hf, hfi, _huniq⟩ := hu (fun j => if j = i then 1 else 0)
  have hfi' : ∀ j, f (x j) = if j = i then 1 else 0 := hfi
  have hsum := ((hv f hf).2).symm.trans (hw f hf).2
  simpa only [hfi', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using hsum

end SplineBounds

#print axioms SplineBounds.lift_eq
#print axioms SplineBounds.ordered_nodes
#print axioms SplineBounds.unisolvent
#print axioms SplineBounds.exact_unique
