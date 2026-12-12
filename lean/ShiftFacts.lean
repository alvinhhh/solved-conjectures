import Witness
import TernaryProjection
import TernaryHyperplane
import SliceCounts

open Finset TernaryWitness
open TernarySlice (countTarget)
open TernaryHyperplane (shiftLoss)
open scoped Classical
namespace JohnsonRavi

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

theorem projection_loss (A B : Finset V) :
    TernaryProjection.loss A B = loss A B := by
  unfold TernaryProjection.loss loss
  refine sum_congr rfl fun v _ => ?_
  rw [sub_eq_iff_eq_add', ← Nat.cast_add, TernaryProjection.nB,
    card_filter_add_card_filter_not]

theorem loss_nonneg (A B : Finset V) : 0 ≤ loss A B :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

variable [Fintype V]

theorem shift_compl (B : Finset V) (v : V) : shiftLoss Bᶜ v = shiftLoss B v := by
  rw [← TernaryHyperplane.shiftLoss_neg B v]
  unfold shiftLoss
  apply congrArg Nat.cast
  refine card_bij (fun x _ => x + v) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨by simpa using h, by simpa using hx⟩
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact ⟨y + -v, mem_filter.mpr ⟨mem_compl.mpr h, by simpa using hy⟩, by simp⟩

theorem loss_compl (A B : Finset V) : loss A Bᶜ = loss A B :=
  sum_congr rfl fun v _ => shift_compl B v

variable [Module (ZMod 3) V]

omit [DecidableEq V] in
/-- If translation never leaves B, each occupied fiber of the projection is full. -/
theorem invariant_dvd (B : Finset V) {v : V} (hv : v ≠ 0)
    (h : ∀ x ∈ B, x + v ∈ B) : 3 ∣ B.card := by
  open TernaryProjection in
    have he : B = pull (proj v) (imageOf v B) := by
      refine Subset.antisymm (subset_pull_image _ _) ?_
      intro x hx
      obtain ⟨y,hy,he⟩ := mem_image.mp (mem_pull.mp hx)
      obtain ⟨a,ha⟩ := same_line.mp he.symm
      rw [← sub_add_cancel x y, ← ha]
      have three : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 1+1 := by decide
      rcases three a with rfl | rfl | rfl
      · simpa using hy
      · simpa [add_comm] using h y hy
      · rw [add_smul, one_smul, add_comm _ y, ← add_assoc]
        exact h _ (h y hy)
    exact ⟨_, (congrArg Finset.card he).trans (pull_card hv _)⟩

/-- All nonzero shifts have an integral loss of at least one off multiples of three. -/
theorem base_scale (A B : Finset V) :
    (countTarget 1 A.card B.card : ℝ) ≤ loss A B := by
  by_cases hd : 3 ∣ B.card
  · have hz : countTarget 1 A.card B.card = 0 := by
      simp [countTarget, Nat.mod_one, Nat.mod_eq_zero_of_dvd hd]
    rw [hz, Nat.cast_zero]
    exact loss_nonneg A B
  have h : (A.card - 1 : ℕ) ≤ (A.erase 0).card := by
    by_cases h : 0 ∈ A
    · have := card_erase_add_one h
      omega
    rw [erase_eq_of_notMem h]
    omega
  have hu : countTarget 1 A.card B.card ≤ A.card - 1 := by
    simp only [countTarget, Nat.mod_one, zero_mul, zero_add]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans_eq (Nat.mul_one _)
  calc
    _ ≤ ((A.erase 0).card : ℝ) := Nat.cast_le.mpr (hu.trans h)
    _ = ∑ _v ∈ A.erase 0, (1:ℝ) := by simp
    _ ≤ ∑ v ∈ A.erase 0, shiftLoss B v := by
      refine sum_le_sum fun v hv => ?_
      have hp : 0 < (B.filter fun x => x + v ∉ B).card := by
        by_contra! he
        apply hd
        apply invariant_dvd B (mem_erase.mp hv).1
        intro x hx
        by_contra hn
        exact (not_lt.mpr he) (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,hn⟩⟩)
      unfold shiftLoss
      exact_mod_cast Nat.succ_le_of_lt hp
    _ ≤ loss A B := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)

/-- In the first ambient dimension that fits the shifts, loss per shift is at
most L because there is at most one exit from each three-cycle. -/
theorem top_shift (B : Finset V) {L : ℕ} (hN : Fintype.card V = 3*L) (v : V) :
    (B.card:ℝ) - L ≤ (nB B v:ℝ) := by
  by_cases hv : v = 0
  · simp [hv, nB]
  have hq := TernaryProjection.quotient_card hv
  have hi : (TernaryProjection.imageOf v B).card ≤ L := by
    have := card_le_univ (TernaryProjection.imageOf v B)
    omega
  rw [sub_le_comm]
  exact (TernaryProjection.line_loss B v).trans (Nat.cast_le.mpr hi)

end JohnsonRavi
