import HungSample

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

variable {k a : ℕ}

private def rest (x : Fin (k+2) → ℝ) (j : Fin (k+2)) (l : Fin (k+1)) (t : ℝ) :=
  Finset.univ.filter fun b => x (j.succAbove (l.succAbove b)) < t

private theorem pair_counts (x : Fin (k+2) → ℝ) (j : Fin (k+2)) (l : Fin (k+1))
    (h : x (j.succAbove l) < x j) :
    (Finset.univ.filter fun i => x i < x (j.succAbove l)).card =
      (rest x j l (x (j.succAbove l))).card ∧
    (Finset.univ.filter fun i => x i < x j).card = (rest x j l (x j)).card + 1 := by
  have split (t : ℝ) : (Finset.univ.filter fun i => x i < t).card =
      (if x j < t then 1 else 0) + ((if x (j.succAbove l) < t then 1 else 0) +
        (rest x j l t).card) := by
    have e := Fin.sum_univ_succAbove (fun i => if x i < t then (1 : ℕ) else 0) j
    rw [Fin.sum_univ_succAbove _ l] at e
    simpa [rest] using e
  constructor
  · rw [split, ite_eq_right (not_lt_of_ge h.le), ite_eq_right (lt_irrefl _), zero_add, zero_add]
  · rw [split, ite_eq_right (lt_irrefl _), ite_eq_left h, zero_add, Nat.add_comm 1]

private theorem cell_data (x : Fin (k+2) → ℝ) (j : Fin (k+2)) (l : Fin (k+1))
    (s : Finset (Fin k)) (hs : s ∈ choiceSet k a) (hc : x ∈ pairCell s j l) :
    (Finset.univ.filter fun i => x i < x j).card = a + 1 ∧
    (Finset.univ.filter fun i => x i < x (j.succAbove l)).card = a ∧
    s = rest x j l (x (j.succAbove l)) := by
  obtain ⟨hlt, hb⟩ := hc
  have he (t : ℝ) (hu : x (j.succAbove l) ≤ t) (ht : t ≤ x j) :
      rest x j l t = s := by
    ext b
    simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := hb b
    by_cases hbs : b ∈ s
    · rw [ite_eq_left hbs] at h
      exact iff_of_true (lt_of_lt_of_le h hu) hbs
    · rw [ite_eq_right hbs] at h
      exact iff_of_false (not_lt_of_ge (ht.trans h.le)) hbs
  obtain ⟨hl, hj⟩ := pair_counts x j l hlt
  rw [hj, hl, he _ hlt.le le_rfl, he _ le_rfl hlt.le, (Finset.mem_powersetCard.mp hs).2]
  exact ⟨rfl, rfl, rfl⟩

theorem pair_partition {k a : ℕ} (ha : a ≤ k) (x : Fin (k+2) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ → ℝ)
    (hr : ∀ j, rankVal x ((Finset.univ.filter fun l => x l < x j).card+1) = x j)
    (hex : ∀ b, b < k+2 → ∃! j, (Finset.univ.filter fun l => x l < x j).card = b) :
    f (rankVal x (a+1)) (rankVal x (a+2)) =
      ∑ j : Fin (k+2), ∑ l : Fin (k+1), ∑ s ∈ choiceSet k a,
        (pairCell s j l).indicator (fun z => f (z (j.succAbove l)) (z j)) x := by
  obtain ⟨j, hj, uj⟩ := hex (a+1) (by omega)
  obtain ⟨i, hi, ui⟩ := hex a (by omega)
  have hlt : x i < x j := by
    by_contra! h
    have hsub : (Finset.univ.filter fun b => x b < x j) ⊆
        (Finset.univ.filter fun b => x b < x i) :=
      Finset.monotone_filter_right _ fun _ _ hb => lt_of_lt_of_le hb h
    have := Finset.card_le_card hsub
    omega
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ j from fun he => hlt.ne (congrArg x he))
  let s := rest x j l (x (j.succAbove l))
  obtain ⟨hl, hu⟩ := pair_counts x j l hlt
  have hcard : s.card = a := hl.symm.trans hi
  have hs : s ∈ choiceSet k a := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  have he : s = rest x j l (x j) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.monotone_filter_right _ fun _ _ hb => lt_trans hb hlt
    · omega
  have hc : x ∈ pairCell s j l := by
    refine ⟨hlt, ?_⟩
    intro b
    split_ifs with hb
    · exact (Finset.mem_filter.mp hb).2
    · rw [he] at hb
      have hn : ¬ x (j.succAbove (l.succAbove b)) < x j :=
        fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact lt_of_le_of_ne (le_of_not_gt hn) (hx.ne (Fin.ne_succAbove _ _))
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem s hs]
      · have ri := hr (j.succAbove l)
        have rj := hr j
        rw [hi] at ri
        rw [hj] at rj
        change rankVal x (a+2) = x j at rj
        rw [Set.indicator_of_mem hc, ri, rj]
      · intro t ht hne
        exact Set.indicator_of_notMem (fun h => hne (cell_data x j l t ht h).2.2) _
    · intro m _ hne
      refine Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem ?_ _
      intro h
      exact hne (Fin.succAbove_right_injective (ui _ (cell_data x j m t ht h).2.1))
  · intro p _ hne
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun t ht =>
      Set.indicator_of_notMem ?_ _
    intro h
    exact hne (uj _ (cell_data x p m t ht h).1)

end HungSample
