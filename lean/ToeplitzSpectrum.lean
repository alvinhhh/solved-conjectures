import ToeplitzGram
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! Independence of the initial shifts without a choice of pivot columns. -/
namespace ToeplitzBits.Layers
open Finset Polynomial

variable {F C I B : Type*} [Field F]

/-- A nonempty sum of distinct powers below the number of test points
cannot vanish at every point. -/
theorem some_nonzero (points : Finset F) (T : Finset C) (j : C → ℕ)
    (hne : T.Nonempty) (deg : ∀ c ∈ T, j c < points.card)
    (uniq : ∀ c ∈ T, ∀ d ∈ T, j c = j d → c = d) :
    ∃ z ∈ points, ∑ c ∈ T, z ^ j c ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := hne
  let p : F[X] := ∑ c ∈ T, X ^ j c
  have coeff : p.coeff (j x) = 1 := by
    unfold p
    rw [finsetSum_coeff, sum_eq_single_of_mem x hx]
    · exact coeff_X_pow_self _
    · intro c hc ne
      rw [coeff_X_pow, ite_eq_right (fun e => ne (uniq c hc x hx e.symm))]
  have bound : p.natDegree ≤ points.card - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro c hc
    rw [natDegree_X_pow]
    have := deg c hc
    omega
  by_contra! van
  have zero : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p points
    · intro z hz
      simpa [p, eval_finsetSum] using van z hz
    · have := deg x hx
      omega
  simp [zero] at coeff

/-- Each projection reads a geometric progression on its own copy of
the cyclic block and vanishes on the other copies. -/
theorem spectral_independent [Fintype I] [DecidableEq B] (two : (2 : F) = 0)
    {S : Finset C} {lev : C → ℕ} {D : C → I → ℤ}
    (points : ℕ → Finset F) (copy : C → B) (j : C → ℕ)
    (row : ℕ → B → F → I → F)
    (small : ∀ c ∈ S, j c < (points (lev c)).card)
    (uniq : ∀ c ∈ S, ∀ d ∈ S, lev c = lev d → copy c = copy d → j c = j d → c = d)
    (read : ∀ c ∈ S, ∀ b, ∀ z ∈ points (lev c),
      ∑ i, row (lev c) b z i * (D c i : F) = if copy c = b then z^j c else 0) :
    Independent S lev D := by
  classical
  intro m T sub ne same
  obtain ⟨x,hx⟩ := ne
  let U := T.filter fun c => copy c = copy x
  have usub : U ⊆ T := filter_subset _ _
  obtain ⟨z,hz,nz⟩ := some_nonzero (points m) U j
    ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    (fun c hc => by simpa only [same c (usub hc)] using small c (sub (usub hc)))
    (fun c hc d hd => uniq c (sub (usub hc)) d (sub (usub hd))
      ((same c (usub hc)).trans (same d (usub hd)).symm)
      ((mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm))
  by_contra! even
  have cast_zero (i : I) : ∑ c ∈ T, (D c i : F) = 0 := by
    obtain ⟨k,hk⟩ := even i
    rw [← Int.cast_sum, hk, Int.cast_mul, Int.cast_ofNat, two, zero_mul]
  apply nz
  unfold U
  rw [sum_filter]
  calc
    _ = ∑ c ∈ T, ∑ i, row m (copy x) z i * (D c i : F) := by
      refine sum_congr rfl fun c hc => ?_
      have h := read c (sub hc) (copy x) z
      rw [same c hc] at h
      exact (h hz).symm
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun i _ => by rw [← mul_sum, cast_zero, mul_zero]

end ToeplitzBits.Layers

namespace ToeplitzBits.Layers
open Finset

/-- From integer sign identities and nonvanishing characters of each
block, obtain both the full fiber bound and the Shannon bound. -/
theorem spectral_entropy {F : Type*} [Field F] (two : (2 : F) = 0)
    {h W n t : ℕ} {u : ℤ → Bool} {q : ℤ} (hq : q ≠ 0)
    {S : Finset (Fin W)} {lev : Fin W → ℕ} {D : Fin W → Fin t × Fin n → ℤ}
    (G : Fin n → Fin n → ℤ) (rows : Fin t → Fin n → Fin h)
    (sums : ∀ k, ∑ i, G i k = -1)
    (gram : ∀ i k, ∑ j, G j i * G j k = (if i = k then q else 0) - 1)
    (rep : ∀ c ∈ S, ∀ b j, 2^lev c * readColumn u c (rows b j) =
      ∑ k, G j k * D c (b,k))
    (points : ℕ → Finset F) (copy : Fin W → Fin t) (j : Fin W → ℕ)
    (row : ℕ → Fin t → F → Fin t × Fin n → F)
    (small : ∀ c ∈ S, j c < (points (lev c)).card)
    (uniq : ∀ c ∈ S, ∀ d ∈ S, lev c = lev d → copy c = copy d → j c = j d → c = d)
    (read : ∀ c ∈ S, ∀ b, ∀ z ∈ points (lev c),
      ∑ i, row (lev c) b z i * (D c i : F) = if copy c = b then z^j c else 0) :
    (∀ x, (fiber (response h W u) x).card ≤ 2^(W - S.card)) ∧
    (S.card : ℝ) ≤ entropy (response h W u) :=
  packed_entropy G rows hq sums gram
    (spectral_independent two points copy j row small uniq read) rep

end ToeplitzBits.Layers

#print axioms ToeplitzBits.Layers.some_nonzero
#print axioms ToeplitzBits.Layers.spectral_independent
#print axioms ToeplitzBits.Layers.spectral_entropy
