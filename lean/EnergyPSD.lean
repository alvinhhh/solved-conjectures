import EnergyBase
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace Energy

open Matrix
noncomputable section

private def outer (u : V → ℝ) := vecMulVec u u

private theorem outer_psd (u : V → ℝ) : (outer u).PosSemidef := by
  simpa [outer] using posSemidef_vecMulVec_self_star u

private def gram {ι : Type} [Fintype ι] (f : ι → V → ℝ) :=
  ∑ i, outer (f i)

private theorem gram_psd {ι : Type} [Fintype ι] (f : ι → V → ℝ) :
    (gram f).PosSemidef := by
  classical
  suffices ∀ s : Finset ι, (∑ i ∈ s, outer (f i)).PosSemidef from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (outer_psd _).add ih

private def grid : V → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

private def clique (a : Fin 3) : V → ℝ :=
  Sum.elim (fun _ => 0) (fun x => if x.1 = a then 1 else 0)

/-- Half the all-ones matrix on the grid and the all-ones matrix on each clique. -/
def K : Matrix V V ℝ := (1 / 2 : ℝ) • outer grid + gram clique

theorem K_psd : K.PosSemidef :=
  ((outer_psd grid).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (gram_psd _)

@[simp] private theorem K_ll (x y : Fin 4 × Fin 4) :
    K (.inl x) (.inl y) = 1 / 2 := by
  simp [K, outer, vecMulVec_apply, gram, Matrix.sum_apply, grid, clique]

@[simp] private theorem K_lr (x : Fin 4 × Fin 4) (y : Fin 3 × Fin 8) :
    K (.inl x) (.inr y) = 0 := by
  simp [K, outer, vecMulVec_apply, gram, Matrix.sum_apply, grid, clique]

@[simp] private theorem K_rl (x : Fin 3 × Fin 8) (y : Fin 4 × Fin 4) :
    K (.inr x) (.inl y) = 0 := by
  simp [K, outer, vecMulVec_apply, gram, Matrix.sum_apply, grid, clique]

@[simp] private theorem K_rr (x y : Fin 3 × Fin 8) :
    K (.inr x) (.inr y) = if x.1 = y.1 then 1 else 0 := by
  simp [K, outer, vecMulVec_apply, gram, Matrix.sum_apply, grid, clique, eq_comm]

theorem K_trace : K.trace = 32 := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  norm_num [Fintype.card_prod]

private theorem K_one : K *ᵥ 1 = (8 : ℝ) • (1 : V → ℝ) := by
  funext x
  cases x with
  | inl p => norm_num [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.card_prod]
  | inr p =>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
    norm_num

private theorem outer_one {u : V → ℝ} (h : ∑ x, u x = 0) :
    outer u *ᵥ 1 = 0 := by
  funext i
  change ∑ j, (u i * u j) * (1 : ℝ) = 0
  simp only [mul_one, ← Finset.mul_sum, h, mul_zero]

private def line (p : Fin 4 × Fin 4 → Fin 4) (i : Fin 4) : V → ℝ :=
  Sum.elim (fun x => (if p x = i then 1 else 0) - 1 / 4) (fun _ => 0)

private def lines : Matrix V V ℝ :=
  gram (line Prod.fst) + gram (line Prod.snd)

private theorem lines_psd : lines.PosSemidef := (gram_psd _).add (gram_psd _)

private theorem lines_one : lines *ᵥ 1 = 0 := by
  have hr (i : Fin 4) : ∑ x, line Prod.fst i x = 0 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type_right]
    norm_num [line, Finset.sum_sub_distrib]
  have hc (i : Fin 4) : ∑ x, line Prod.snd i x = 0 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
    norm_num [line, Finset.sum_sub_distrib]
  simp only [lines, gram, add_mulVec, sum_mulVec, outer_one (hr _), outer_one (hc _),
    Finset.sum_const_zero, add_zero]

private theorem line_entry (p : Fin 4 × Fin 4 → Fin 4) (x y : Fin 4 × Fin 4) :
    gram (line p) (.inl x) (.inl y) = (if p x = p y then 1 else 0) - 1 / 4 := by
  simp only [gram, Matrix.sum_apply, outer, vecMulVec_apply, line, Sum.elim_inl,
    sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp [ite_mul, mul_ite, eq_comm]

private theorem lines_ll (x y : Fin 4 × Fin 4) :
    lines (.inl x) (.inl y) =
      ((if x.1 = y.1 then 1 else 0) - 1 / 4) + ((if x.2 = y.2 then 1 else 0) - 1 / 4) := by
  simp only [lines, Matrix.add_apply, line_entry]

@[simp] private theorem lines_right (x : V) (y : Fin 3 × Fin 8) :
    lines x (.inr y) = 0 := by
  simp [lines, gram, Matrix.sum_apply, outer, vecMulVec_apply, line]

@[simp] private theorem lines_left (x : Fin 3 × Fin 8) (y : V) :
    lines (.inr x) y = 0 := by
  simp [lines, gram, Matrix.sum_apply, outer, vecMulVec_apply, line]

private def incidence (u v x : V) : ℝ :=
  (if x = u then 1 else 0) - (if x = v then 1 else 0)

private def edge (u v : V) := outer (incidence u v)

private theorem edge_one (u v : V) : edge u v *ᵥ 1 = 0 := by
  apply outer_one
  simp only [incidence, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]

private theorem edge_entry (u v x y : V) (h : x ≠ y) :
    edge u v x y =
      -(if x = u ∧ y = v then 1 else 0) - (if x = v ∧ y = u then 1 else 0) := by
  simp only [edge, outer, vecMulVec_apply, incidence]
  split_ifs <;> norm_num <;> grind

private def g : V := .inl (0, 0)
private def c (i : Fin 3) : V := .inr (i, 0)

private def links : Matrix V V ℝ :=
  edge g (c 0) + edge (c 0) (c 1) + edge (c 1) (c 2) + edge (c 2) g

private theorem links_psd : links.PosSemidef :=
  (((outer_psd _).add (outer_psd _)).add (outer_psd _)).add (outer_psd _)

private theorem links_one : links *ᵥ 1 = 0 := by
  simp only [links, add_mulVec, edge_one, add_zero]

-- Matching the off-diagonal entries suffices for matrices with the same row sums.
private theorem ext_rows {A B : Matrix V V ℝ}
    (hs : A *ᵥ 1 = B *ᵥ 1) (hoff : ∀ x y, x ≠ y → A x y = B x y) : A = B := by
  apply Matrix.ext
  intro x y
  obtain rfl | h := eq_or_ne x y
  · have hzero : (A - B) *ᵥ 1 = 0 := by rw [sub_mulVec, hs, sub_self]
    have hsum : ∑ j, (A - B) x j = 0 := by
      simpa only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] using congrFun hzero x
    rw [Finset.sum_eq_single x (fun j _ hj => by
      rw [Matrix.sub_apply, hoff x j hj.symm, sub_self]) (by simp)] at hsum
    exact sub_eq_zero.mp hsum
  · exact hoff x y h

private theorem offdiag (x y : V) (h : x ≠ y) :
    (graph.lapMatrix ℝ + K - (8 : ℝ) • (1 : Matrix V V ℝ)) x y =
      (lines + links) x y := by
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.add_apply, diagonal_apply_ne _ h, Matrix.smul_apply, Matrix.one_apply_ne h,
    smul_zero, sub_zero, zero_sub, SimpleGraph.adjMatrix_apply, links, edge_entry _ _ _ _ h]
  rcases x with ⟨⟨a,b⟩⟩ | ⟨⟨a,b⟩⟩ <;> rcases y with ⟨⟨d,e⟩⟩ | ⟨⟨d,e⟩⟩
  · by_cases ha : a = d <;> by_cases hb : b = e
    · exact (h (by rw [ha, hb])).elim
    all_goals norm_num [graph, adj, lines_ll, g, c, ha, hb]
  · fin_cases d <;> norm_num [graph, adj, g, c, Prod.mk.injEq, and_assoc]
  · fin_cases a <;> norm_num [graph, adj, g, c, Prod.mk.injEq, and_assoc, and_comm, and_left_comm]
  · simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq] at h
    fin_cases a <;> fin_cases d <;>
      norm_num [graph, adj, g, c, Prod.mk.injEq] at h ⊢ <;>
      simp_all

private theorem decomposition :
    graph.lapMatrix ℝ + K - (8 : ℝ) • (1 : Matrix V V ℝ) = lines + links := by
  apply ext_rows _ offdiag
  rw [sub_mulVec, add_mulVec, graph.lapMatrix_mulVec_one_eq_zero ℝ, K_one,
    smul_mulVec, one_mulVec, zero_add, sub_self, add_mulVec, lines_one, links_one, zero_add]

theorem residual_psd :
    (graph.lapMatrix ℝ + K - (8 : ℝ) • (1 : Matrix V V ℝ)).PosSemidef := by
  rw [decomposition]
  exact lines_psd.add links_psd

end
end Energy

#print axioms Energy.K
#print axioms Energy.K_psd
#print axioms Energy.K_trace
#print axioms Energy.residual_psd
