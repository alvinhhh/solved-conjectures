import KnappPolynomial

/-! The minor in each summand contracts a basis of A and deletes the rest of A.
Its feasible sets on E \ A are the sets D for which B ∪ D is feasible. -/
open Finset
open scoped Classical
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]

def minorRank (G : IntervalGreedoid α) (B V : Finset α) : ℕ :=
  (V.powerset.filter fun D => G.feasible (B ∪ D)).sup Finset.card

theorem minor_rank (G : IntervalGreedoid α) {B V : Finset α}
    (hf : G.feasible B) (hd : Disjoint B V) :
    minorRank G B V = rank G (B ∪ V) - B.card := by
  unfold minorRank
  apply le_antisymm
  · apply Finset.sup_le
    intro D hD
    obtain ⟨hsub,hfeas⟩ := mem_filter.mp hD
    have hDV := mem_powerset.mp hsub
    have hle := card_le_rank G hfeas (union_subset_union (Finset.Subset.refl B) hDV)
    rw [card_union_of_disjoint (Disjoint.mono_right hDV hd)] at hle
    omega
  · obtain ⟨D,hD,hBD⟩ := exists_basis_superset G (B ∪ V) B hf subset_union_left
    have hDV : D \ B ⊆ V := by
      intro e he
      obtain ⟨hed,heb⟩ := mem_sdiff.mp he
      exact (mem_union.mp (hD.2.1 hed)).resolve_left heb
    have hdmem : D \ B ∈ V.powerset.filter (fun X => G.feasible (B ∪ X)) := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hDV, ?_⟩
      rw [union_sdiff_of_subset hBD]
      exact hD.1
    rw [← IsBasis.card_eq_rank G hD, ← card_sdiff_of_subset hBD]
    exact Finset.le_sup hdmem

theorem minor_tutte {R : Type*} [CommRing R] (G : IntervalGreedoid α)
    (E : Finset α) (b : Finset α → Finset α) (hb : Selects G E b)
    {A : Finset α} (ha : A ⊆ E) (x y : R) :
    tutte (minorRank G (b A)) (E \ A) x y = tutte (cr G b A) (E \ A) x y := by
  have hB := hb A ha
  have h : ∀ V, V ⊆ E \ A → minorRank G (b A) V = cr G b A V := by
    intro V hv
    apply minor_rank G hB.1
    exact disjoint_left.mpr fun _ he hf => (mem_sdiff.mp (hv hf)).2 (hB.2.1 he)
  unfold tutte
  apply Finset.sum_congr rfl
  intro V hv
  rw [h _ (Finset.Subset.refl _), h V (mem_powerset.mp hv)]

/-- The convolution using the ranks computed directly from the feasible
subsets of each minor. -/
def convolution {R : Type*} [CommRing R] (G : IntervalGreedoid α)
    (E : Finset α) (b : Finset α → Finset α) (x y : R) : R :=
  ∑ A ∈ E.powerset, tutte (rank G) A 0 y *
    tutte (minorRank G (b A)) (E \ A) x 0

theorem convolution_eq {R : Type*} [CommRing R] (G : IntervalGreedoid α)
    (E : Finset α) (b : Finset α → Finset α) (hb : Selects G E b) (x y : R) :
    convolution G E b x y =
      ∑ A ∈ E.powerset, tutte (rank G) A 0 y * tutte (cr G b A) (E \ A) x 0 := by
  apply Finset.sum_congr rfl
  intro A ha
  rw [minor_tutte G E b hb (mem_powerset.mp ha)]

theorem basis_selects (G : IntervalGreedoid α) (E : Finset α) :
    Selects G E (basis G) := fun A _ => basis_spec G A

/-- Specialization at y = 1, with the remaining indeterminate translated by 1. -/
theorem at_one_coefficients (G : IntervalGreedoid α) (E : Finset α)
    (b : Finset α → Finset α) (hb : Selects G E b)
    (he : tutte (rank G) E (1 + Polynomial.X : Polynomial ℤ) 1 =
      convolution G E b (1 + Polynomial.X : Polynomial ℤ) 1) :
    CoefficientsAgree G E b := by
  rw [convolution_eq G E b hb] at he
  simp only [tutte_zero_one] at he
  intro k hk
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff (rank G E - k)) he
  rw [coeff_tutte_count G E k hk] at hc
  simpa only [Polynomial.finsetSum_coeff, coeff_restriction_mul_minor, convAt] using hc

#print axioms minor_rank
#print axioms minor_tutte
#print axioms convolution_eq
#print axioms basis_selects
#print axioms at_one_coefficients
end Knapp
