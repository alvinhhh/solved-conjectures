import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PairMonotone

/-- The first elementary symmetric sum. -/
noncomputable def e1 {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i

/-- The second elementary symmetric sum, expressed through power sums. -/
noncomputable def e2 {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ((e1 x) ^ 2 - ∑ i, (x i) ^ 2) / 2

/-- The second elementary symmetric sum divided by the first. -/
noncomputable def pairRatio {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := e2 x / e1 x

/-- With at least two positive entries, the sum of squares exceeds each square. -/
theorem sum_sq_gt_term {ι : Type*} [Fintype ι] [Nontrivial ι]
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) (i : ι) :
    (x i) ^ 2 < ∑ j, (x j) ^ 2 := by
  classical
  obtain ⟨j, hji⟩ := exists_ne i
  apply Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j)
  · simpa only [pow_two] using mul_pos (hx j) (hx j)
  · intro k _ _
    exact sq_nonneg (x k)

/-- Adding a strictly positive vector strictly increases the pair ratio. -/
theorem pairRatio_lt_add {ι : Type*} [Fintype ι] [Nontrivial ι]
    (x z : ι → ℝ) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) :
    pairRatio x < pairRatio (fun i => x i + z i) := by
  classical
  let X : ℝ := ∑ i, x i
  let Z : ℝ := ∑ i, z i
  let Q : ℝ := ∑ i, (x i) ^ 2
  let T : ℝ := ∑ i, (z i) ^ 2
  let C : ℝ := ∑ i, x i * z i
  have hX : 0 < X :=
    Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hZ : 0 < Z :=
    Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty
  have hQ (i : ι) : (x i) ^ 2 < Q := sum_sq_gt_term x hx i
  have hcoefficient (i : ι) : 0 < X ^ 2 - 2 * X * x i + Q := by
    nlinarith only [hQ i, sq_nonneg (X - x i)]
  have hweighted : 0 < ∑ i, z i * (X ^ 2 - 2 * X * x i + Q) :=
    Finset.sum_pos (fun i _ => mul_pos (hz i) (hcoefficient i)) Finset.univ_nonempty
  have hweighted_eq :
      (∑ i, z i * (X ^ 2 - 2 * X * x i + Q)) =
        (X ^ 2 + Q) * Z - (2 * X) * C := by
    calc
      _ = ∑ i, ((X ^ 2 + Q) * z i - (2 * X) * (x i * z i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (X ^ 2 + Q) * Z - (2 * X) * C := by
        dsimp [Z, C]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hT : T ≤ Z ^ 2 := by
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => (hz i).le)
  have htotal :
      0 < (X ^ 2 + Q) * Z - (2 * X) * C + X * (Z ^ 2 - T) := by
    rw [hweighted_eq] at hweighted
    exact add_pos_of_pos_of_nonneg hweighted (mul_nonneg hX.le (sub_nonneg.mpr hT))
  have hsum : (∑ i, (x i + z i)) = X + Z := by
    exact Finset.sum_add_distrib
  have hsquares : (∑ i, (x i + z i) ^ 2) = Q + 2 * C + T := by
    calc
      _ = ∑ i, ((x i) ^ 2 + 2 * (x i * z i) + (z i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = Q + 2 * C + T := by
        dsimp [Q, C, T]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  unfold pairRatio e2 e1
  rw [hsum, hsquares]
  rw [div_lt_div_iff₀ hX (add_pos hX hZ)]
  change ((X ^ 2 - Q) / 2) * (X + Z) <
    (((X + Z) ^ 2 - (Q + 2 * C + T)) / 2) * X
  nlinarith only [htotal]

/-- For any finite index type with at least two elements, increasing every
positive entry strictly increases `e2 / e1`. -/
theorem pairRatio_strict_mono {ι : Type*} [Fintype ι] [Nontrivial ι]
    (x y : ι → ℝ) (hx : ∀ i, 0 < x i) (hxy : ∀ i, x i < y i) :
    pairRatio x < pairRatio y := by
  let z : ι → ℝ := fun i => y i - x i
  have hz : ∀ i, 0 < z i := fun i => sub_pos.mpr (hxy i)
  have hy : y = fun i => x i + z i := by
    funext i
    dsimp [z]
    ring
  rw [hy]
  exact pairRatio_lt_add x z hx hz

end PairMonotone
