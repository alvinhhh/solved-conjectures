import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RadialDesign

section Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem off_diagonal_sum_comm (a : I → I → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, a i j) =
      ∑ j, ∑ i ∈ Finset.univ.erase j, a i j := by
  apply Finset.sum_comm'
  intro i j
  simp [ne_comm]

private theorem off_diagonal_row_sum (R : I → I → ℝ) (D : ℕ)
    (hdiag : ∀ i, R i i = (D : ℝ))
    (hrow : ∀ i, ∑ j, R i j = (Fintype.card I : ℝ)) (i : I) :
    ∑ j ∈ Finset.univ.erase i, R i j = (Fintype.card I : ℝ) - (D : ℝ) := by
  have hs := Finset.sum_erase_add Finset.univ (R i) (Finset.mem_univ i)
  rw [hdiag, hrow] at hs
  linarith

/-- Summing a pair certificate against a normalized row matrix. -/
theorem radial_pair_energy_sum_le (w : I → ℝ) (u R : I → I → ℝ)
    (D : ℕ) (c : ℝ) (K : ℝ → ℝ)
    (hdiag : ∀ i, R i i = (D : ℝ))
    (hrow : ∀ i, ∑ j, R i j = (Fintype.card I : ℝ))
    (hpair : ∀ i j, i ≠ j →
      2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2 ≤
        (w i) ^ 2 * R i j + (w j) ^ 2 * R j i) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      (2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2)) ≤
        2 * ((Fintype.card I : ℝ) - (D : ℝ)) * ∑ i, (w i) ^ 2 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ.erase i) (fun j hj ↦
      hpair i j (Finset.ne_of_mem_erase hj).symm))
  have hfirst : (∑ i, ∑ j ∈ Finset.univ.erase i, (w i) ^ 2 * R i j) =
      ((Fintype.card I : ℝ) - (D : ℝ)) * ∑ i, (w i) ^ 2 := by
    simp_rw [← Finset.mul_sum, off_diagonal_row_sum R D hdiag hrow]
    rw [← Finset.sum_mul, mul_comm]
  have hsecond : (∑ i, ∑ j ∈ Finset.univ.erase i, (w j) ^ 2 * R j i) =
      ((Fintype.card I : ℝ) - (D : ℝ)) * ∑ i, (w i) ^ 2 := by
    rw [off_diagonal_sum_comm]
    exact hfirst
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [hfirst, hsecond] at hsum
  simp_rw [Finset.sum_add_distrib]
  nlinarith

omit [Fintype I] [DecidableEq I] in
private theorem pair_energy_nonneg (w : I → ℝ) (u : I → I → ℝ)
    (c : ℝ) (K : ℝ → ℝ) (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hK : ∀ i j, i ≠ j → 0 ≤ K (u i j)) (i j : I) (hij : i ≠ j) :
    0 ≤ 2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2 := by
  exact add_nonneg
    (mul_nonneg (le_of_lt (mul_pos (mul_pos (by norm_num) (hw i)) (hw j)))
      (hK i j hij))
    (mul_nonneg hc.le (sq_nonneg _))

omit [DecidableEq I] in
private theorem weight_square_sum_pos [Nonempty I] (w : I → ℝ)
    (hw : ∀ i, 0 < w i) : 0 < ∑ i, (w i) ^ 2 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hi : 0 < (w i) ^ 2 := sq_pos_of_pos (hw i)
  have hle : (w i) ^ 2 ≤ ∑ j, (w j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
  exact hi.trans_le hle

/-- The dimension cannot exceed the number of positive-weight rows. -/
theorem radial_dimension_bound [Nonempty I]
    (w : I → ℝ) (u R : I → I → ℝ) (D : ℕ) (c : ℝ) (K : ℝ → ℝ)
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hdiag : ∀ i, R i i = (D : ℝ))
    (hrow : ∀ i, ∑ j, R i j = (Fintype.card I : ℝ))
    (hK : ∀ i j, i ≠ j → 0 ≤ K (u i j))
    (hpair : ∀ i j, i ≠ j →
      2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2 ≤
        (w i) ^ 2 * R i j + (w j) ^ 2 * R j i) :
    (D : ℝ) ≤ (Fintype.card I : ℝ) := by
  have hsum := radial_pair_energy_sum_le w u R D c K hdiag hrow hpair
  have hnonneg : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
      (2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2) := by
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg fun j hj ↦
      pair_energy_nonneg w u c K hw hc hK i j (Finset.ne_of_mem_erase hj).symm
  have hpos := weight_square_sum_pos w hw
  nlinarith

/-- The dimension bound with natural-number cardinality. -/
theorem radial_card_bound [Nonempty I]
    (w : I → ℝ) (u R : I → I → ℝ) (D : ℕ) (c : ℝ) (K : ℝ → ℝ)
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hdiag : ∀ i, R i i = (D : ℝ))
    (hrow : ∀ i, ∑ j, R i j = (Fintype.card I : ℝ))
    (hK : ∀ i j, i ≠ j → 0 ≤ K (u i j))
    (hpair : ∀ i j, i ≠ j →
      2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2 ≤
        (w i) ^ 2 * R i j + (w j) ^ 2 * R j i) :
    D ≤ Fintype.card I := by
  exact Nat.cast_le.mp (radial_dimension_bound w u R D c K hw hc hdiag hrow hK hpair)

/-- Equality in the dimension bound forces equal weights and vanishing off-diagonal kernel. -/
theorem radial_equality_rigidity
    (w : I → ℝ) (u R : I → I → ℝ) (D : ℕ) (c : ℝ) (K : ℝ → ℝ)
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hdiag : ∀ i, R i i = (D : ℝ))
    (hrow : ∀ i, ∑ j, R i j = (Fintype.card I : ℝ))
    (hK : ∀ i j, i ≠ j → 0 ≤ K (u i j))
    (hpair : ∀ i j, i ≠ j →
      2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2 ≤
        (w i) ^ 2 * R i j + (w j) ^ 2 * R j i)
    (hcard : (Fintype.card I : ℝ) = (D : ℝ)) :
    (∀ i j, w i = w j) ∧ (∀ i j, i ≠ j → K (u i j) = 0) := by
  have hsum := radial_pair_energy_sum_le w u R D c K hdiag hrow hpair
  rw [hcard, sub_self, mul_zero, zero_mul] at hsum
  have hnonneg (i j : I) (hij : i ≠ j) :=
    pair_energy_nonneg w u c K hw hc hK i j hij
  have hrow_nonneg (i : I) : 0 ≤ ∑ j ∈ Finset.univ.erase i,
      (2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2) :=
    Finset.sum_nonneg fun j hj ↦ hnonneg i j (Finset.ne_of_mem_erase hj).symm
  have hzero (i j : I) (hij : i ≠ j) :
      2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2 = 0 := by
    have hinner := Finset.single_le_sum
      (fun k hk ↦ hnonneg i k (Finset.ne_of_mem_erase hk).symm)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have houter := Finset.single_le_sum (fun k _ ↦ hrow_nonneg k)
      (Finset.mem_univ i)
    exact le_antisymm ((hinner.trans houter).trans hsum) (hnonneg i j hij)
  have hequal (i j : I) : w i = w j := by
    by_cases hij : i = j
    · rw [hij]
    have hz := hzero i j hij
    have hkernel : 0 ≤ 2 * w i * w j * K (u i j) :=
      mul_nonneg (le_of_lt (mul_pos (mul_pos (by norm_num) (hw i)) (hw j)))
        (hK i j hij)
    have hs : (w i - w j) ^ 2 = 0 := by
      nlinarith [sq_nonneg (w i - w j)]
    nlinarith [sq_nonneg (w i - w j)]
  refine ⟨hequal, ?_⟩
  intro i j hij
  have hz := hzero i j hij
  rw [hequal i j, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (ne_of_gt (mul_pos (mul_pos (by norm_num) (hw j)) (hw j)))

end Matrix

section Harmonic

variable {I L : Type*} [Fintype I] [Fintype L]

/-- Vanishing weighted harmonic moments normalize every row. -/
theorem harmonic_row_sum (f : L → I → ℝ) (h : L → ℝ → ℝ) (u : I → I → ℝ)
    (hmoment : ∀ i l, ∑ j, f l j * h l (u i j) = 0) (i : I) :
    (∑ j, (1 + ∑ l, f l j / f l i * h l (u i j))) = (Fintype.card I : ℝ) := by
  have hzero (l : L) : (∑ j, f l j / f l i * h l (u i j)) = 0 := by
    calc
      _ = (∑ j, f l j * h l (u i j)) * (f l i)⁻¹ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [div_eq_mul_inv]
        ring
      _ = 0 := by rw [hmoment]; simp
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp [hzero]

omit [Fintype I] in
/-- Nonzero radial factors cancel on the diagonal. -/
theorem harmonic_row_diagonal (f : L → I → ℝ) (h : L → ℝ → ℝ)
    (u : I → I → ℝ) (K : ℝ → ℝ) (D : ℕ)
    (hf : ∀ l i, f l i ≠ 0) (hu : ∀ i, u i i = 1)
    (hK : ∀ t, K t = 1 + ∑ l, h l t) (hD : K 1 = (D : ℝ)) (i : I) :
    (1 + ∑ l, f l i / f l i * h l (u i i)) = (D : ℝ) := by
  simp only [hu, div_self (hf _ _), one_mul]
  rw [← hK 1, hD]

/-- The row-matrix theorem specialized to vanishing harmonic moments. -/
theorem harmonic_radial_theorem [DecidableEq I] [Nonempty I]
    (w : I → ℝ) (f : L → I → ℝ) (h : L → ℝ → ℝ)
    (u : I → I → ℝ) (K : ℝ → ℝ) (D : ℕ) (c : ℝ)
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hf : ∀ l i, f l i ≠ 0) (hu : ∀ i, u i i = 1)
    (hK : ∀ t, K t = 1 + ∑ l, h l t) (hD : K 1 = (D : ℝ))
    (hmoment : ∀ i l, ∑ j, f l j * h l (u i j) = 0)
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ K (u i j))
    (hpair : ∀ i j, i ≠ j →
      2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2 ≤
        (w i) ^ 2 * (1 + ∑ l, f l j / f l i * h l (u i j)) +
        (w j) ^ 2 * (1 + ∑ l, f l i / f l j * h l (u j i))) :
    ((∑ i, ∑ j ∈ Finset.univ.erase i,
        (2 * w i * w j * K (u i j) + c * (w i - w j) ^ 2)) ≤
      2 * ((Fintype.card I : ℝ) - (D : ℝ)) * ∑ i, (w i) ^ 2) ∧
    (D : ℝ) ≤ (Fintype.card I : ℝ) ∧
    ((Fintype.card I : ℝ) = (D : ℝ) →
      (∀ i j, w i = w j) ∧ (∀ i j, i ≠ j → K (u i j) = 0)) := by
  let R : I → I → ℝ := fun i j ↦ 1 + ∑ l, f l j / f l i * h l (u i j)
  have hdiag : ∀ i, R i i = (D : ℝ) :=
    harmonic_row_diagonal f h u K D hf hu hK hD
  have hrow : ∀ i, ∑ j, R i j = (Fintype.card I : ℝ) :=
    harmonic_row_sum f h u hmoment
  exact ⟨radial_pair_energy_sum_le w u R D c K hdiag hrow hpair,
    radial_dimension_bound w u R D c K hw hc hdiag hrow hnonneg hpair,
    radial_equality_rigidity w u R D c K hw hc hdiag hrow hnonneg hpair⟩

end Harmonic

end RadialDesign

#print axioms RadialDesign.radial_pair_energy_sum_le
#print axioms RadialDesign.radial_dimension_bound
#print axioms RadialDesign.radial_card_bound
#print axioms RadialDesign.radial_equality_rigidity
#print axioms RadialDesign.harmonic_row_sum
#print axioms RadialDesign.harmonic_row_diagonal
#print axioms RadialDesign.harmonic_radial_theorem
