import Mathlib.Algebra.Polynomial.Eval.Defs
import KnappAxioms
import KnappConclusion
import KnappSource

/-! Knapp's interval-greedoid convolution conjecture. -/
open Finset
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]

/-- The full polynomial identity in Conjecture 4.3.4 implies that the feasible
sets on E are exactly the independent sets of a matroid with ground set E.
The basis used in each contraction may be any basis of that restriction. -/
theorem conjecture_4_3_4 (G : IntervalGreedoid α) (E : Finset α)
    (b : Finset α → Finset α) (hb : Selects G E b)
    (he : tutte (rank G) E (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) =
      convolution G E b (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ)
        (MvPolynomial.X (1 : Fin 2))) :
    ∃ M : Matroid α, M.E = (E : Set α) ∧
      ∀ I : Finset α, M.Indep (I : Set α) ↔ G.feasible I ∧ I ⊆ E := by
  rw [convolution_eq G E b hb] at he
  exact matroid_of_hereditary G E
    (hereditary_of_coefficients G E b hb (coefficients_agree G E b he))

/-- In fact it suffices to assume equality as polynomials in x at y = 1. -/
theorem at_one (G : IntervalGreedoid α) (E : Finset α)
    (b : Finset α → Finset α) (hb : Selects G E b)
    (he : tutte (rank G) E (Polynomial.X : Polynomial ℤ) 1 =
      convolution G E b (Polynomial.X : Polynomial ℤ) 1) :
    ∃ M : Matroid α, M.E = (E : Set α) ∧
      ∀ I : Finset α, M.Indep (I : Set α) ↔ G.feasible I ∧ I ⊆ E := by
  let f : Polynomial ℤ →+* Polynomial ℤ := Polynomial.eval₂RingHom Polynomial.C
    (1 + Polynomial.X)
  have hx : f Polynomial.X = 1 + Polynomial.X := by simp [f]
  have hs := congrArg f he
  simp only [convolution, map_sum, map_mul, map_tutte, hx, map_zero, map_one] at hs
  exact matroid_of_hereditary G E
    (hereditary_of_coefficients G E b hb (at_one_coefficients G E b hb hs))

#print axioms conjecture_4_3_4
#print axioms at_one
end Knapp
