import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace BinomialRows.Weighted

open Finset

variable {ι γ α β : Type*} [Fintype ι] [DecidableEq γ] [DecidableEq α] [DecidableEq β]

private def mult (w : ι → α) (i : ι) : ℝ :=
  ((univ.filter (fun j => w j = w i)).card : ℝ)

/-- Indices with the same label have total reciprocal multiplicity at most one. -/
private theorem label_sum (w : ι → α) (I : Finset ι)
    (h : ∀ i ∈ I, ∀ j ∈ I, w i = w j) :
    (∑ i ∈ I, 1 / mult w i) ≤ 1 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  have hs : I ⊆ univ.filter (fun i => w i = w j) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, h i hi j hj⟩
  have hp : 0 < mult w j :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨j, hs hj⟩)
  calc
    _ = ∑ _i ∈ I, 1 / mult w j := by
      refine sum_congr rfl fun i hi => ?_
      unfold mult
      rw [h i hi j hj]
    _ = (I.card : ℝ) / mult w j := by
      rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ 1 := by
      rw [div_le_iff₀ hp, one_mul]
      exact Nat.cast_le.mpr (card_le_card hs)

/-- Count the contributors to each suffix before summing over suffixes. -/
private theorem suffix_sum (w : ι → α) (I : Finset ι) (A : Finset β)
    (U : ι → Finset β) (hsub : ∀ i ∈ I, U i ⊆ A)
    (huniq : ∀ i j, ∀ v ∈ U i, v ∈ U j → w i = w j) :
    (∑ i ∈ I, ((U i).card : ℝ) / mult w i) ≤ (A.card : ℝ) := by
  calc
    _ = ∑ i ∈ I, ∑ v ∈ A, if v ∈ U i then 1 / mult w i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub i hi),
        sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ _v ∈ A, (1 : ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [← sum_filter]
      exact label_sum w _ fun i hi j hj =>
        huniq i j v (mem_filter.mp hi).2 (mem_filter.mp hj).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- A color supports one unit of total weight across the indices using it.
Here U consists of the suffixes after prepending each index's block label. -/
theorem cut_sum (c : ι → γ) (w : ι → α) (T U : ι → Finset β)
    (hT : ∀ i, (T i).Nonempty)
    (hcol : ∀ i j, c i = c j → T i = T j)
    (hsub : ∀ i, U i ⊆ T i)
    (huniq : ∀ i j, ∀ v ∈ U i, v ∈ U j → w i = w j) :
    (∑ i, ((U i).card : ℝ) /
      (((Finset.univ.filter (fun j => w j = w i)).card : ℝ) * (T i).card)) ≤
      ((Finset.univ.image c).card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image c) (g := c)
    (fun i hi => mem_image_of_mem c hi)]
  calc
    _ ≤ ∑ _y ∈ univ.image c, (1 : ℝ) := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      let I := univ.filter (fun i => c i = c j)
      have he : ∀ i ∈ I, T i = T j :=
        fun i hi => hcol i j (mem_filter.mp hi).2
      have hp : 0 < ((T j).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hT j))
      calc
        _ = ∑ i ∈ I, ((U i).card : ℝ) / mult w i / (T j).card := by
          refine sum_congr rfl fun i hi => ?_
          rw [he i hi, div_mul_eq_div_div]
          rfl
        _ ≤ 1 := by
          rw [← Finset.sum_div, div_le_iff₀ hp, one_mul]
          refine suffix_sum w I (T j) U ?_ huniq
          intro i hi
          rw [← he i hi]
          exact hsub i
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

end BinomialRows.Weighted
