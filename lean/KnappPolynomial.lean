import KnappRows
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff

open Finset
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]
open scoped Classical

/-- The rank expansion, with the two variables supplied in a commutative ring. -/
def tutte {R : Type*} [CommRing R] (r : Finset α → ℕ) (D : Finset α)
    (x y : R) : R :=
  ∑ A ∈ D.powerset, (x - 1) ^ (r D - r A) * (y - 1) ^ (A.card - r A)

/-- The convolution as a literal equality of polynomials in two indeterminates. -/
def Identity (G : IntervalGreedoid α) (E : Finset α)
    (b : Finset α → Finset α) : Prop :=
  tutte (rank G) E (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) =
    ∑ A ∈ E.powerset,
      tutte (rank G) A (0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X (1 : Fin 2)) *
        tutte (cr G b A) (E \ A) (MvPolynomial.X (0 : Fin 2)) 0

omit [DecidableEq α] in
theorem map_tutte {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r : Finset α → ℕ) (D : Finset α) (x y : R) :
    f (tutte r D x y) = tutte r D (f x) (f y) := by
  classical
  simp only [tutte, map_sum, map_mul, map_pow, map_sub, map_one]

/-- The specialization `x = 1 + t`, `y = 1`, with integer coefficients. -/
def specialize : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => if i = 0 then 1 + Polynomial.X else 1)

@[simp] theorem specialize_x :
    specialize (MvPolynomial.X (0 : Fin 2)) = 1 + Polynomial.X := by
  simp [specialize]

@[simp] theorem specialize_y :
    specialize (MvPolynomial.X (1 : Fin 2)) = 1 := by
  simp [specialize]

theorem rank_eq_card_iff_feasible (G : IntervalGreedoid α) (U : Finset α) :
    rank G U = U.card ↔ G.feasible U := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := exists_basis G U
    have hcard : B.card = U.card := (IsBasis.card_eq_rank G hB).trans h
    have hBU : B = U := Finset.eq_of_subset_of_card_le hB.2.1 hcard.ge
    exact hBU ▸ hB.1
  · exact rank_eq_card G

theorem tutte_rank_y_one {R : Type*} [CommRing R] (G : IntervalGreedoid α)
    (D : Finset α) (x : R) :
    tutte (rank G) D x 1 =
      ∑ U ∈ D.powerset, if G.feasible U then (x - 1) ^ (rank G D - U.card) else 0 := by
  classical
  unfold tutte
  apply Finset.sum_congr rfl
  intro U hU
  by_cases hf : G.feasible U
  · simp [hf, rank_eq_card G hf]
  · have hr : U.card - rank G U ≠ 0 := by
      have hle := rank_le_card G U
      have hne : rank G U ≠ U.card :=
        fun h => hf ((rank_eq_card_iff_feasible G U).mp h)
      omega
    simp [hf, zero_pow hr]

theorem tutte_zero_one (G : IntervalGreedoid α) (D : Finset α) :
    tutte (rank G) D (0 : Polynomial ℤ) 1 =
      Polynomial.C (alt G (rank G D) D) := by
  classical
  rw [tutte_rank_y_one]
  simp only [alt, map_sum]
  apply Finset.sum_congr rfl
  intro U hU
  split_ifs <;> simp

omit [DecidableEq α] in
theorem tutte_x_zero (r : Finset α → ℕ) (D : Finset α) :
    tutte r D (1 + Polynomial.X : Polynomial ℤ) 0 =
      ∑ V ∈ D.powerset,
        Polynomial.C ((-1 : ℤ) ^ (V.card - r V)) * Polynomial.X ^ (r D - r V) := by
  classical
  unfold tutte
  apply Finset.sum_congr rfl
  intro V hV
  simp [mul_comm]

theorem coeff_tutte_count (G : IntervalGreedoid α) (E : Finset α) (k : ℕ)
    (hk : k ≤ rank G E) :
    (tutte (rank G) E (1 + Polynomial.X : Polynomial ℤ) 1).coeff (rank G E - k) =
      countAt G E k := by
  classical
  rw [tutte_rank_y_one]
  simp only [add_sub_cancel_left, Polynomial.finsetSum_coeff, countAt]
  apply Finset.sum_congr rfl
  intro U hU
  by_cases hf : G.feasible U
  · have hle : U.card ≤ rank G E := card_le_rank G hf (Finset.mem_powerset.mp hU)
    have heq : (rank G E - k = rank G E - U.card) ↔ U.card = k := by omega
    simp [hf, Polynomial.coeff_X_pow, heq]
  · simp [hf]

theorem coeff_restriction_mul_minor (G : IntervalGreedoid α) (E : Finset α)
    (b : Finset α → Finset α) (k : ℕ) (A : Finset α) :
    (Polynomial.C (alt G (rank G A) A) *
      tutte (cr G b A) (E \ A) (1 + Polynomial.X : Polynomial ℤ) 0).coeff
        (rank G E - k) =
      ∑ V ∈ (E \ A).powerset, rowTerm G E b k A V := by
  classical
  rw [tutte_x_zero, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro V hV
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : cr G b A (E \ A) - cr G b A V = rank G E - k
  · simp [rowTerm, h]
  · simp [rowTerm, h, Ne.symm h]

theorem coefficients_agree (G : IntervalGreedoid α) (E : Finset α)
    (b : Finset α → Finset α) (hid : Identity G E b) : CoefficientsAgree G E b := by
  classical
  unfold Identity at hid
  have hs := congrArg specialize hid
  simp only [map_tutte, map_sum, map_mul, specialize_x, specialize_y,
    map_zero, tutte_zero_one] at hs
  intro k hk
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff (rank G E - k)) hs
  rw [coeff_tutte_count G E k hk] at hc
  simpa only [Polynomial.finsetSum_coeff, coeff_restriction_mul_minor, convAt] using hc

#print axioms rank_eq_card_iff_feasible
#print axioms tutte_rank_y_one
#print axioms tutte_zero_one
#print axioms tutte_x_zero
#print axioms coeff_tutte_count
#print axioms coeff_restriction_mul_minor
#print axioms coefficients_agree

end Knapp
