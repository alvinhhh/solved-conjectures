import LiuMedians
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic.Abel
import Mathlib.Topology.Order.DenselyOrdered

/-! The side-length result for actual midpoint distances in a real inner product space. -/
namespace Liu
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma side_square (A B C : E) :
    dist B C ^ 2 = dist C A ^ 2 + dist A B ^ 2 - 2 * ⟪B-A, C-A⟫_ℝ := by
  rw [dist_comm A B, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show B-C = (B-A)-(C-A) by abel, norm_sub_sq_real]
  ring

theorem median_distance (A B C : E) :
    median (dist B C) (dist C A) (dist A B) = dist A (midpoint ℝ B C) := by
  have h : (2 : ℝ) • (midpoint ℝ B C - A) = (B-A)+(C-A) := by
    rw [two_smul, show (midpoint ℝ B C - A) + (midpoint ℝ B C - A) =
      (midpoint ℝ B C + midpoint ℝ B C) - (A+A) by abel, midpoint_add_self]
    abel
  have hnorm : ‖(B-A)+(C-A)‖ = 2 * dist A (midpoint ℝ B C) := by
    rw [← h, dist_comm, dist_eq_norm, norm_smul]
    norm_num
  have hp := parallelogram_law_with_norm ℝ (B-A) (C-A)
  rw [hnorm, show (B-A)-(C-A) = B-C by abel, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_eq_norm, dist_comm B A] at hp
  unfold median
  have he : 2*dist C A ^ 2 + 2*dist A B ^ 2 - dist B C ^ 2 =
      (2*dist A (midpoint ℝ B C))^2 := by linarith
  rw [he, Real.sqrt_sq (by positivity)]
  ring

/-- The inequality and its equality locus for arbitrary distinct non-obtuse vertices. -/
theorem vertices (A B C : E) (hBC : B ≠ C) (hCA : C ≠ A) (hAB : A ≠ B)
    (hA : 0 ≤ ⟪B-A, C-A⟫_ℝ) (hB : 0 ≤ ⟪C-B, A-B⟫_ℝ) (hC : 0 ≤ ⟪A-C, B-C⟫_ℝ) :
    let M := dist A (midpoint ℝ B C)^3 + dist B (midpoint ℝ C A)^3 +
      dist C (midpoint ℝ A B)^3
    let D := (Real.sqrt 2 + 5*Real.sqrt 5)/(8+8*Real.sqrt 2) *
      (dist B C ^ 3 + dist C A ^ 3 + dist A B ^ 3)
    M ≤ D ∧ (M = D ↔
      (⟪B-A, C-A⟫_ℝ = 0 ∧ dist C A = dist A B) ∨
      (⟪C-B, A-B⟫_ℝ = 0 ∧ dist A B = dist B C) ∨
      (⟪A-C, B-C⟫_ℝ = 0 ∧ dist B C = dist C A)) := by
  have p := side_square A B C
  have q := side_square B C A
  have r' := side_square C A B
  have th := conjecture5 (dist_pos.mpr hBC) (dist_pos.mpr hCA) (dist_pos.mpr hAB)
    (by linarith) (by linarith) (by linarith)
  rw [median_distance, median_distance, median_distance] at th
  refine ⟨th.1, th.2.trans ?_⟩
  unfold RightIsosceles
  rw [show (dist B C ^ 2 = dist C A ^ 2 + dist A B ^ 2) ↔
        ⟪B-A, C-A⟫_ℝ = 0 by constructor <;> intro <;> linarith,
      show (dist C A ^ 2 = dist A B ^ 2 + dist B C ^ 2) ↔
        ⟪C-B, A-B⟫_ℝ = 0 by constructor <;> intro <;> linarith,
      show (dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2) ↔
        ⟪A-C, B-C⟫_ℝ = 0 by constructor <;> intro <;> linarith]

end Liu

namespace Liu
open Real Set

/-- No smaller constant works even when all three angles are strictly acute. -/
theorem best_acute {K : ℝ} (bound : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    a^2 < b^2+c^2 → b^2 < c^2+a^2 → c^2 < a^2+b^2 →
    median a b c ^ 3 + median b c a ^ 3 + median c a b ^ 3 ≤ K*(a^3+b^3+c^3)) :
    (√2 + 5*√5)/(8+8*√2) ≤ K := by
  let f := fun t : ℝ => median (√t) 1 1 ^ 3 + median 1 1 (√t) ^ 3 + median 1 (√t) 1 ^ 3
  let g := fun t : ℝ => K*((√t)^3+1^3+1^3)
  have hf : Continuous f := by unfold f median; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hs : Ioo (1:ℝ) 2 ⊆ {t | f t ≤ g t} := by
    intro t ht
    obtain ⟨hl, hu⟩ := ht
    have h : 0 < t := by linarith
    exact bound (√t) 1 1 (by positivity) (by norm_num) (by norm_num)
      (by linarith [Real.sq_sqrt h.le]) (by linarith [Real.sq_sqrt h.le])
      (by linarith [Real.sq_sqrt h.le])
  have hcl := closure_minimal hs (isClosed_le hf hg)
  rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)] at hcl
  have h2 : f 2 ≤ g 2 := hcl (right_mem_Icc.mpr (by norm_num))
  have e : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have he := (conjecture5 (a := √2) (b := 1) (c := 1) (by positivity)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)).2.mpr
    (Or.inl ⟨by linarith, rfl⟩)
  unfold f g at h2
  rw [he] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

end Liu

namespace Liu
open Real
open scoped EuclideanGeometry InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_nonneg {A B C : E} (h : ∠ B A C ≤ π / 2) :
    0 ≤ ⟪B-A, C-A⟫_ℝ :=
  le_of_not_gt fun hn => h.not_gt (InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp hn)

/-- Liu (4.5) on the closed angle range, with all three choices of right vertex. -/
theorem nonobtuse_triangle (A B C : E) (hBC : B ≠ C) (hCA : C ≠ A) (hAB : A ≠ B)
    (hA : ∠ B A C ≤ π / 2) (hB : ∠ C B A ≤ π / 2) (hC : ∠ A C B ≤ π / 2) :
    let M := dist A (midpoint ℝ B C)^3 + dist B (midpoint ℝ C A)^3 +
      dist C (midpoint ℝ A B)^3
    let D := (√2 + 5*√5)/(8+8*√2) * (dist B C ^ 3 + dist C A ^ 3 + dist A B ^ 3)
    M ≤ D ∧ (M = D ↔
      (∠ B A C = π / 2 ∧ dist C A = dist A B) ∨
      (∠ C B A = π / 2 ∧ dist A B = dist B C) ∨
      (∠ A C B = π / 2 ∧ dist B C = dist C A)) := by
  have h := vertices A B C hBC hCA hAB (inner_nonneg hA) (inner_nonneg hB) (inner_nonneg hC)
  simp only [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h
  exact h

/-- Strict inequality for every acute triangle, with medians measured to the midpoints. -/
theorem acute_triangle (A B C : E) (hBC : B ≠ C) (hCA : C ≠ A) (hAB : A ≠ B)
    (hA : ∠ B A C < π / 2) (hB : ∠ C B A < π / 2) (hC : ∠ A C B < π / 2) :
    dist A (midpoint ℝ B C)^3 + dist B (midpoint ℝ C A)^3 + dist C (midpoint ℝ A B)^3 <
      (√2 + 5*√5)/(8+8*√2) * (dist B C ^ 3 + dist C A ^ 3 + dist A B ^ 3) := by
  obtain ⟨hle, heq⟩ := nonobtuse_triangle A B C hBC hCA hAB hA.le hB.le hC.le
  apply lt_of_le_of_ne hle
  intro h
  rcases heq.mp h with e | e | e
  · exact hA.ne e.1
  · exact hB.ne e.1
  · exact hC.ne e.1

end Liu
