import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Matrix.Spectrum

/-! Laplacian energy and an upper bound from a positive semidefinite correction. -/

namespace Energy

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Laplacian energy, centered at the graph's mean degree. -/
noncomputable def LE (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : V, |(G.isHermitian_lapMatrix ℝ).eigenvalues i -
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)|

/-- The index in `LE` counts each root with its algebraic multiplicity. -/
theorem laplacian_roots (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpoly.roots =
      Finset.univ.val.map (G.isHermitian_lapMatrix ℝ).eigenvalues := by
  simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
    (G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues

theorem laplacian_trace (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
  calc
    _ = ∑ i : V, (G.degree i : ℝ) := by
      simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    _ = _ := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem sum_centered_eigenvalues {d : ℝ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = d) :
    ∑ i : V, ((G.isHermitian_lapMatrix ℝ).eigenvalues i - d) = 0 := by
  cases isEmpty_or_nonempty V with
  | inl h => exact Fintype.sum_empty _
  | inr h =>
    have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have ht : (G.lapMatrix ℝ).trace = ∑ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i :=
      (G.isHermitian_lapMatrix ℝ).trace_eq_sum_eigenvalues
    rw [Finset.sum_sub_distrib, ← ht, laplacian_trace, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hd, mul_comm (Fintype.card V : ℝ),
      div_mul_cancel₀ _ hn, sub_self]

private lemma abs_centered (x d : ℝ) :
    |x - d| = (x - d) + 2 * max (d - x) 0 := by
  rcases le_total d x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      ← neg_sub x d, two_mul, ← add_assoc, add_neg_cancel, zero_add]

/-- Only eigenvalues below the mean contribute to this equivalent expression. -/
theorem LE_eq_twice_deficit {d : ℝ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = d) :
    LE G = 2 * ∑ i : V, max (d - (G.isHermitian_lapMatrix ℝ).eigenvalues i) 0 := by
  unfold LE
  simp_rw [hd, abs_centered]
  rw [Finset.sum_add_distrib, sum_centered_eigenvalues G hd, zero_add, Finset.mul_sum]

/-- In an eigenbasis of A, the diagonal of K covers all deficits below d. -/
theorem deficit_le_trace {d : ℝ} {A K : Matrix V V ℝ} (hA : A.IsHermitian)
    (hK : K.PosSemidef) (hL : (A + K - d • (1 : Matrix V V ℝ)).PosSemidef) :
    ∑ i, max (d - hA.eigenvalues i) 0 ≤ K.trace := by
  let C := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) (star hA.eigenvectorUnitary)
  have preserve (M : Matrix V V ℝ) (hM : M.PosSemidef) : (C M).PosSemidef := by
    unfold C
    rw [Unitary.conjStarAlgAut_star_apply]
    exact hM.conjTranspose_mul_mul_same _
  have hdiag : C A = Matrix.diagonal hA.eigenvalues :=
    hA.conjStarAlgAut_star_eigenvectorUnitary
  have ht : (C K).trace = K.trace := by
    unfold C
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle,
      ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mul]
  have h := preserve _ hL
  rw [map_sub, map_add, map_smul, map_one, hdiag] at h
  rw [← ht, Matrix.trace]
  refine Finset.sum_le_sum fun i _ => max_le ?_ (preserve K hK).diag_nonneg
  have hi := h.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi
  exact sub_le_iff_le_add'.mpr (sub_nonneg.mp hi)

/-- A positive semidefinite correction lifting the Laplacian to at least dI
bounds the Laplacian energy by twice its trace, for d the mean degree. -/
theorem energy_bound {d : ℝ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Matrix V V ℝ)
    (hd : 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = d)
    (hK : K.PosSemidef)
    (hL : (G.lapMatrix ℝ + K - d • (1 : Matrix V V ℝ)).PosSemidef) :
    LE G ≤ 2 * K.trace := by
  rw [LE_eq_twice_deficit G hd]
  exact mul_le_mul_of_nonneg_left (deficit_le_trace (G.isHermitian_lapMatrix ℝ) hK hL)
    zero_le_two

end Energy

#print axioms Energy.LE
#print axioms Energy.laplacian_roots
#print axioms Energy.laplacian_trace
#print axioms Energy.sum_centered_eigenvalues
#print axioms Energy.LE_eq_twice_deficit
#print axioms Energy.deficit_le_trace
#print axioms Energy.energy_bound
