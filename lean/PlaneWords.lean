import PlaneBase
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Analysis.SpecificLimits.Basic

/-! Counting words that leave at least one target point uncovered. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

omit [Fintype α]

private def missing (D : Family α) (m : ℕ) (x : α) : Finset (Fin m → Finset α) := by
  classical
  exact (Fintype.piFinset fun _ : Fin m => D).filter (fun w => missWord α m w x)

private theorem tail_union (D : Family α) (M : Finset α) (m : ℕ) :
    tail D M m = ((M.biUnion (missing D m)).card : ℝ) / (D.card : ℝ)^m := by
  classical
  unfold tail
  congr 3
  ext w
  simp only [mem_filter, mem_biUnion, missing]
  constructor
  · rintro ⟨hw, x, hx, hm⟩
    exact ⟨x, hx, hw, hm⟩
  · rintro ⟨x, hx, hw, hm⟩
    exact ⟨hw, x, hx, hm⟩

/-- To miss every point of a nonempty set, each letter must avoid that set. -/
private theorem missing_inter (D : Family α) (m : ℕ) (E : Finset α) (hE : E.Nonempty) :
    E.inf' hE (missing D m) =
      Fintype.piFinset fun _ : Fin m => D.filter (fun L => Disjoint L E) := by
  classical
  ext w
  rw [mem_inf', Fintype.mem_piFinset]
  constructor
  · intro hw i
    obtain ⟨x, hx⟩ := hE
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp (mem_filter.mp (hw x hx)).1 i,
      disjoint_right.mpr fun y hy => (mem_filter.mp (hw y hy)).2 i⟩
  · intro hw x hx
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (hw i)).1,
      fun i => disjoint_right.mp (mem_filter.mp (hw i)).2 hx⟩

private theorem avoidance_rate (D : Family α) (hD : D.Nonempty) (E : Finset α) :
    ((D.filter fun L => Disjoint L E).card : ℝ) / D.card = 1 - hit D E := by
  have hd : (D.card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  rw [eq_sub_iff_add_eq, hit, ← add_div, ← Nat.cast_add, hits,
    card_filter_add_card_filter_not, div_self hd]

private theorem missing_probability (D : Family α) (hD : D.Nonempty)
    (E : Finset α) (hE : E.Nonempty) (m : ℕ) :
    ((E.inf' hE (missing D m)).card : ℝ) / (D.card : ℝ)^m = (1 - hit D E)^m := by
  rw [missing_inter, Fintype.card_piFinset_const, Nat.cast_pow, ← div_pow,
    avoidance_rate D hD]

private theorem avoidance_series (D : Family α) (p : ℝ) (hf : fair D p)
    (E : Finset α) (hE : E.Nonempty) :
    HasSum (fun m : ℕ => (1 - hit D E)^m) (hit D E)⁻¹ := by
  have hlo : 0 ≤ 1 - hit D E := by
    rw [← avoidance_rate D hf.1]
    positivity
  obtain ⟨x, hx⟩ := hE
  have hpos : 0 < hit D E := by
    apply hf.2.1.trans_le
    rw [← hf.2.2 x, hit, hit]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro L hL
    obtain ⟨hL, h⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨hL, fun hd => h (hd.mono_right (singleton_subset_iff.mpr hx))⟩
  simpa only [sub_sub_cancel] using
    hasSum_geometric_of_lt_one hlo (sub_lt_self (1 : ℝ) hpos)

private theorem tail_expansion (D : Family α) (hD : D.Nonempty) (M : Finset α) (m : ℕ) :
    tail D M m = ∑ E ∈ M.powerset with E.Nonempty,
      (-1 : ℝ)^(E.card+1) * (1 - hit D E)^m := by
  classical
  have h := congrArg (fun z : ℤ => (z : ℝ)) (inclusion_exclusion_card_biUnion M (missing D m))
  push_cast at h
  rw [tail_union, h, sum_div, ← sum_coe_sort (M.powerset.filter (·.Nonempty))]
  refine sum_congr rfl fun E _ => ?_
  rw [mul_div_assoc, missing_probability D hD]

theorem tail_hasSum (D : Family α) (p : ℝ) (hf : fair D p) (M : Finset α) :
    HasSum (tail D M) (exactTime D M) := by
  rw [show tail D M = _ from funext (tail_expansion D hf.1 M)]
  unfold exactTime
  refine hasSum_sum fun E hE => ?_
  rw [div_eq_mul_inv]
  exact (avoidance_series D p hf E (mem_filter.mp hE).2).mul_left _

private theorem singleton_series (D : Family α) (p : ℝ) (hf : fair D p) (x : α) :
    HasSum (fun m : ℕ => ((missing D m x).card : ℝ) / (D.card : ℝ)^m) p⁻¹ := by
  have h := avoidance_series D p hf {x} (singleton_nonempty x)
  rw [hf.2.2 x] at h
  have heq (m : ℕ) := missing_probability D hf.1 {x} (singleton_nonempty x) m
  simp only [inf'_singleton, hf.2.2] at heq
  simp_rw [heq]
  exact h

theorem exact_bounds (D : Family α) (p : ℝ) (hf : fair D p) (M : Finset α) :
    0 ≤ exactTime D M ∧ exactTime D M ≤ (M.card : ℝ)/p := by
  have hs := tail_hasSum D p hf M
  constructor
  · refine hasSum_le (fun m => ?_) hasSum_zero hs
    rw [tail_union]
    positivity
  · have hsum : HasSum (fun m : ℕ => ∑ x ∈ M,
        ((missing D m x).card : ℝ) / (D.card : ℝ)^m) ((M.card : ℝ)/p) := by
      simpa only [sum_const, nsmul_eq_mul, div_eq_mul_inv] using
        (hasSum_sum (s := M) fun x _ => singleton_series D p hf x)
    refine hasSum_le (fun m => ?_) hs hsum
    rw [tail_union, ← sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le


end
end SteinerTime

#print axioms SteinerTime.tail_hasSum
#print axioms SteinerTime.exact_bounds
