import HyperBase
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Polynomial bounds and the Newton positivity criterion for affine tail arguments. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HyperMean
open Finset Polynomial
open scoped fwdDiff

private def fallPoly : ℕ → ℝ[X] → ℝ[X]
  | 0, _ => 1
  | k + 1, p => p * fallPoly k (p - 1)

private theorem eval_fallPoly (k : ℕ) (p : ℝ[X]) (N : ℝ) :
    (fallPoly k p).eval N = fall (p.eval N) k := by
  induction k generalizing p with
  | zero => simp [fallPoly, fall]
  | succ k ih => rw [fallPoly, eval_mul, ih, eval_sub, eval_one, fall]

private theorem degree_fallPoly (k : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 1) :
    (fallPoly k p).natDegree ≤ k := by
  induction k generalizing p with
  | zero => simp [fallPoly]
  | succ k ih =>
    have hsub : (p - 1).natDegree ≤ 1 :=
      (natDegree_sub_le p 1).trans (max_le hp (by simp))
    rw [fallPoly]
    exact (natDegree_mul_le_of_le hp (ih (p := p - 1) hsub)).trans (Nat.add_comm 1 k).le

private theorem raw_poly (a b : ℝ) {i j : ℕ} (hji : j ≤ i) :
    ∃ P : ℝ[X], P.natDegree ≤ i ∧ ∀ N : ℝ, P.eval N = raw N (a * N + b) i j := by
  let p : ℝ[X] := C a * X + C b
  have hp : p.natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le a X).trans (by simp)) (by simp)
  have hq : (X - p).natDegree ≤ 1 :=
    (natDegree_sub_le X p).trans (max_le (by simp) hp)
  refine ⟨∑ t ∈ range (j + 1),
    C (i.choose t : ℝ) * fallPoly t p * fallPoly (i - t) (X - p), ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro t ht
    have hti : t ≤ i := (Nat.le_of_lt_succ (mem_range.mp ht)).trans hji
    have hleft := (natDegree_C_mul_le (i.choose t : ℝ) (fallPoly t p)).trans
      (degree_fallPoly t hp)
    exact (natDegree_mul_le_of_le hleft (degree_fallPoly (i - t) hq)).trans
      (Nat.add_sub_of_le hti).le
  · intro N
    simp only [raw, eval_finsetSum, eval_mul, eval_C, eval_fallPoly, p, eval_add, eval_X, eval_sub]

private theorem scaled_fall_poly (c : ℝ) (i : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ i ∧ ∀ N : ℝ, P.eval N = c * fall N i := by
  refine ⟨C c * fallPoly i X, (natDegree_C_mul_le c (fallPoly i X)).trans
    (degree_fallPoly i (by simp)), ?_⟩
  intro N
  rw [eval_mul, eval_C, eval_fallPoly, eval_X]

theorem lower_gap_poly (a b c : ℝ) {i j : ℕ} (hji : j ≤ i) :
    ∃ P : ℝ[X], P.natDegree ≤ i ∧
      ∀ N : ℝ, P.eval N = raw N (a * N + b) i j - c * fall N i := by
  obtain ⟨P, hP, eP⟩ := raw_poly a b hji
  obtain ⟨Q, hQ, eQ⟩ := scaled_fall_poly c i
  refine ⟨P - Q, (natDegree_sub_le _ _).trans (max_le hP hQ), ?_⟩
  intro N
  rw [eval_sub, eP, eQ]

theorem upper_gap_poly (a b c : ℝ) {i j : ℕ} (hji : j ≤ i) :
    ∃ P : ℝ[X], P.natDegree ≤ i ∧
      ∀ N : ℝ, P.eval N = (1 - c) * fall N i - raw N (a * N + b) i j := by
  obtain ⟨P, hP, eP⟩ := raw_poly a b hji
  obtain ⟨Q, hQ, eQ⟩ := scaled_fall_poly (1 - c) i
  refine ⟨Q - P, (natDegree_sub_le _ _).trans (max_le hQ hP), ?_⟩
  intro N
  rw [eval_sub, eQ, eP]

private theorem newton_pos {f : ℝ → ℝ} {i N₀ n : ℕ}
    (hf : ∃ P : ℝ[X], P.natDegree ≤ i ∧ ∀ N : ℝ, P.eval N = f N)
    (hpos : ∀ k : ℕ, k ≤ i → 0 < Δ_[(1 : ℝ)]^[k] f (N₀ : ℝ))
    (hn : N₀ ≤ n) : 0 < f (n : ℝ) := by
  obtain ⟨P, hP, eP⟩ := hf
  have he : P.eval = f := funext eP
  subst f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hshift : ((N₀ + m : ℕ) : ℝ) = (N₀ : ℝ) + m • (1 : ℝ) := by
    rw [Nat.cast_add, nsmul_eq_mul, mul_one]
  change 0 < P.eval ((N₀ + m : ℕ) : ℝ)
  rw [hshift, shift_eq_sum_fwdDiff_iter (1 : ℝ) P.eval m (N₀ : ℝ)]
  apply Finset.sum_pos'
  · intro k _
    by_cases hk : k ≤ i
    · rw [nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (hpos k hk).le
    · have hdeg : P.natDegree < k := lt_of_le_of_lt hP (lt_of_not_ge hk)
      simp [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg]
  · refine ⟨0, mem_range.mpr (Nat.succ_pos m), ?_⟩
    rw [Nat.choose_zero_right, one_smul]
    exact hpos 0 (Nat.zero_le i)

theorem lower_gap_pos (a b c : ℝ) {i j N₀ n : ℕ} (hji : j ≤ i)
    (hpos : ∀ k : ℕ, k ≤ i → 0 < Δ_[(1 : ℝ)]^[k]
      (fun N : ℝ => raw N (a * N + b) i j - c * fall N i) (N₀ : ℝ))
    (hn : N₀ ≤ n) : 0 < raw n (a * n + b) i j - c * fall n i :=
  newton_pos (f := fun N => raw N (a * N + b) i j - c * fall N i)
    (lower_gap_poly a b c hji) hpos hn

theorem upper_gap_pos (a b c : ℝ) {i j N₀ n : ℕ} (hji : j ≤ i)
    (hpos : ∀ k : ℕ, k ≤ i → 0 < Δ_[(1 : ℝ)]^[k]
      (fun N : ℝ => (1 - c) * fall N i - raw N (a * N + b) i j) (N₀ : ℝ))
    (hn : N₀ ≤ n) : 0 < (1 - c) * fall n i - raw n (a * n + b) i j :=
  newton_pos (f := fun N => (1 - c) * fall N i - raw N (a * N + b) i j)
    (upper_gap_poly a b c hji) hpos hn

#print axioms lower_gap_poly
#print axioms upper_gap_poly
#print axioms lower_gap_pos
#print axioms upper_gap_pos

end HyperMean
