import HungSample

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

variable {k : ℕ}

private def lowerIndices (x : Fin (k+1) → ℝ) (j : Fin (k+1)) : Finset (Fin k) :=
  Finset.univ.filter fun l => x (j.succAbove l) < x j

private theorem lowerIndices_card (x : Fin (k+1) → ℝ) (j : Fin (k+1)) :
    (lowerIndices x j).card = (Finset.univ.filter fun l => x l < x j).card := by
  refine Finset.card_bij (fun l _ => j.succAbove l) ?_ ?_ ?_
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
  · intro l _ m _ h
    exact Fin.succAbove_right_injective h
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ j from fun e => h.ne (congrArg x e))
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

private theorem mem_oneCell_iff (x : Fin (k+1) → ℝ) (hx : Function.Injective x)
    (j : Fin (k+1)) (s : Finset (Fin k)) :
    x ∈ oneCell s j ↔ s = lowerIndices x j := by
  change (∀ l, if l ∈ s then x (j.succAbove l) < x j else x j < x (j.succAbove l)) ↔ _
  constructor
  · intro h
    ext l
    specialize h l
    simp only [lowerIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hl : l ∈ s
    · rw [ite_eq_left hl] at h
      exact iff_of_true hl h
    · rw [ite_eq_right hl] at h
      exact iff_of_false hl (not_lt_of_ge h.le)
  · rintro rfl l
    simp only [lowerIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    split
    · assumption
    · rename_i h
      exact lt_of_le_of_ne (le_of_not_gt h) (hx.ne (Fin.ne_succAbove j l))

theorem unique_position {a : ℕ} (ha : a ≤ k) (x : Fin (k+1) → ℝ)
    (hx : Function.Injective x) :
    ∃! j, (Finset.univ.filter fun l => x l < x j).card = a := by
  let pos : Fin (k+1) → Fin (k+1) := fun j =>
    ⟨(Finset.univ.filter fun l => x l < x j).card, by
      rw [← lowerIndices_card]
      exact Nat.lt_succ_of_le (by simpa using (Finset.card_le_univ (lowerIndices x j)))⟩
  have grows {i j} (h : x i < x j) : pos i < pos j := by
    change (Finset.univ.filter fun l => x l < x i).card <
      (Finset.univ.filter fun l => x l < x j).card
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hl).2).trans h⟩
    · intro hsub
      exact (lt_irrefl (x i)) (Finset.mem_filter.mp
        (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))).2
  have hinj : Function.Injective pos := by
    intro i j hij
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · exact ((grows h).ne hij).elim
    · exact hx h
    · exact ((grows h).ne hij.symm).elim
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj ⟨a, Nat.lt_succ_of_le ha⟩
  refine ⟨j, congrArg Fin.val hj, ?_⟩
  intro i hi
  apply hinj
  rw [hj]
  exact Fin.ext hi

theorem one_partition {k a : ℕ} (ha : a ≤ k) (x : Fin (k+1) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ)
    (hr : ∀ j, (Finset.univ.filter fun l => x l < x j).card + 1 = a+1 →
      rankVal x (a+1) = x j) :
    f (rankVal x (a+1)) = ∑ j : Fin (k+1), ∑ s ∈ choiceSet k a,
      (oneCell s j).indicator (fun z => f (z j)) x := by
  obtain ⟨j, hj, hu⟩ := unique_position ha x hx
  rw [hr j (congrArg Nat.succ hj), Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [Set.indicator, mem_oneCell_iff x hx, choiceSet, lowerIndices_card, hj]
  · intro i _ hij
    have hi : (Finset.univ.filter fun l => x l < x i).card ≠ a := fun h => hij (hu i h)
    simp [Set.indicator, mem_oneCell_iff x hx, choiceSet, lowerIndices_card, hi]

end HungSample
