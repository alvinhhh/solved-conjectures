import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cartesian coordinates and Euclidean lengths for the moving-point inequalities. -/

namespace CevianProducts

noncomputable section

abbrev Point := ℝ × ℝ

def length (U V : Point) : ℝ :=
  Real.sqrt ((U.1 - V.1) ^ 2 + (U.2 - V.2) ^ 2)

def between (U W V : Point) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    W.1 = (1 - t) * U.1 + t * V.1 ∧ W.2 = (1 - t) * U.2 + t * V.2

def interior (A B C P : Point) : Prop :=
  (B.1 - A.1) * (C.2 - A.2) ≠ (B.2 - A.2) * (C.1 - A.1) ∧
  ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
    P.1 = u * A.1 + v * B.1 + w * C.1 ∧ P.2 = u * A.2 + v * B.2 + w * C.2

def valid (A B C P D E F : Point) : Prop :=
  interior A B C P ∧ length A B ≤ length C A ∧ length C A ≤ length B C ∧
    between B D C ∧ between A P D ∧ between C E A ∧ between B P E ∧
    between A F B ∧ between C P F

def bound (n : ℕ) (x y z : ℝ) : Prop :=
  ∀ A B C P D E F : Point, valid A B C P D E F →
    x * (length P A * length P D) ^ n + y * (length P B * length P E) ^ n +
        z * (length P C * length P F) ^ n <
      1 / 3 * (3 / 4 : ℝ) ^ (n - 1) *
        (max y z * length B C ^ (2 * n) + max x z * length C A ^ (2 * n))

private theorem product_eq (P U D : Point) (q : ℝ) (hq : 0 ≤ q)
    (hs : ((P.1 - U.1) ^ 2 + (P.2 - U.2) ^ 2) *
      ((P.1 - D.1) ^ 2 + (P.2 - D.2) ^ 2) = q ^ 2) :
    length P U * length P D = q := by
  unfold length
  rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)), hs, Real.sqrt_sq hq]

/-- The intersections and all metric hypotheses, including strict interior. -/
theorem configuration :
    valid (0, 1) (-2, 0) (2, 0) (0, 1/15) (0, 0) (7/4, 1/8) (-7/4, 1/8) := by
  refine ⟨⟨by norm_num, 1/15, 7/15, 7/15, ?_⟩, ?_, ?_,
    ⟨1/2, ?_⟩, ⟨14/15, ?_⟩, ⟨1/8, ?_⟩, ⟨8/15, ?_⟩,
    ⟨7/8, ?_⟩, ⟨8/15, ?_⟩⟩
  all_goals first | exact Real.sqrt_le_sqrt (by norm_num) | norm_num [length]

theorem violation : ¬ bound 1 1 1 1 := by
  intro h
  have h0 := h _ _ _ _ _ _ _ configuration
  have ha : length (-2, 0) (2, 0) ^ 2 = 16 := by
    unfold length
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hb : length (2, 0) (0, 1) ^ 2 = 5 := by
    unfold length
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hA : length (0, 1/15) (0, 1) * length (0, 1/15) (0, 0) = 14/225 :=
    product_eq _ _ _ _ (by norm_num) (by norm_num)
  have hB : length (0, 1/15) (-2, 0) * length (0, 1/15) (7/4, 1/8) = 6307/1800 :=
    product_eq _ _ _ _ (by norm_num) (by norm_num)
  have hC : length (0, 1/15) (2, 0) * length (0, 1/15) (-7/4, 1/8) = 6307/1800 :=
    product_eq _ _ _ _ (by norm_num) (by norm_num)
  rw [hA, hB, hC] at h0
  norm_num [ha, hb] at h0

theorem counterexample :
    ¬ bound 1 1 1 1 ∧
    ¬ (∀ n : ℕ, 0 < n → bound n 1 1 1) ∧
    ¬ (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → bound 1 x y z) ∧
    ¬ (∀ n : ℕ, 0 < n → ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → bound n x y z) := by
  exact ⟨violation, fun h => violation (h 1 Nat.one_pos),
    fun h => violation (h 1 1 1 zero_lt_one zero_lt_one zero_lt_one),
    fun h => violation (h 1 Nat.one_pos 1 1 1 zero_lt_one zero_lt_one zero_lt_one)⟩

end

end CevianProducts
