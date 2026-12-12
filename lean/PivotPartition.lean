import PivotMean

namespace GLT

private theorem subs_permuted {b c : List ℕ} (h : b.Perm c) (f : ℕ → ℕ → ℕ → ℚ) :
    subs b f = subs c f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih =>
    rw [subs, subs]
    exact ih _
  | swap a b c =>
    simp only [subs]
    apply subs_congr
    intro i j w _ _ _
    rw [show w+a+b = w+b+a by omega]
    ring
  | trans _ _ ih1 ih2 => exact (ih1 _).trans (ih2 _)

private theorem cap_perm {b c : List ℕ} (h : b.Perm c) (m t : ℕ) :
    cap b m t = cap c m t := subs_permuted h _

/-- Splitting one voter increases the truncated expectation weakly. -/
private theorem cap_split (x y : ℕ) (b : List ℕ) (m t : ℕ) (ht : 0 < t) (hm : t ≤ m) :
    cap ((x+y) :: b) m t ≤ cap (x :: y :: b) m t := by
  simp only [cap, subs]
  apply subs_mono
  intro i j w _ _ _
  have hmin : min t w + min t (w+x+y) ≤ min t (w+x) + min t (w+y) := by omega
  have hrat : (min t w : ℕ) + (min t (w+x+y) : ℕ) ≤
      ((min t (w+x) : ℕ) : ℚ) + (min t (w+y) : ℕ) := by exact_mod_cast hmin
  have ha : 0 ≤ active m t (i+1) (j+1) := by
    rw [active, ite_eq_right (not_lt.mpr hm)]
    exact term_nonneg _ _ _ _
  rw [← active_expand m t i (j+1) ht hm, ← active_expand m t (i+1) j ht hm,
    show w+(x+y) = w+x+y by omega, show w+y+x = w+x+y by omega]
  linear_combination mul_le_mul_of_nonneg_left hrat ha

private theorem cap_unpack (c b : List ℕ) (m t : ℕ) (ht : 0 < t) (hm : t ≤ m)
    (hne : c ≠ []) : cap (c.sum :: b) m t ≤ cap (c ++ b) m t := by
  induction c generalizing b with
  | nil => contradiction
  | cons x c ih =>
    by_cases hc : c = []
    · simp [hc]
    rw [List.sum_cons, List.cons_append]
    calc
      _ ≤ cap (x :: c.sum :: b) m t := cap_split x c.sum b m t ht hm
      _ = cap (c.sum :: x :: b) m t := cap_perm (.swap _ _ _) m t
      _ ≤ cap (c ++ x :: b) m t := ih _ hc
      _ = _ := cap_perm List.perm_middle m t

private theorem cap_partition_append (g : List (List ℕ)) (b : List ℕ) (m t : ℕ)
    (ht : 0 < t) (hm : t ≤ m) (hne : ∀ c ∈ g, c ≠ []) :
    cap (g.map List.sum ++ b) m t ≤ cap (g.flatten ++ b) m t := by
  induction g generalizing b with
  | nil => exact le_rfl
  | cons c g ih =>
    rw [List.map_cons, List.cons_append, List.flatten_cons, List.append_assoc]
    calc
      _ = cap (g.map List.sum ++ c.sum :: b) m t := cap_perm List.perm_middle.symm m t
      _ ≤ cap (g.flatten ++ c.sum :: b) m t := ih _ (fun d hd => hne d (List.mem_cons_of_mem _ hd))
      _ = cap (c.sum :: (g.flatten ++ b)) m t := cap_perm List.perm_middle m t
      _ ≤ _ := cap_unpack _ _ m t ht hm (hne c (by simp))

theorem cap_partition (g : List (List ℕ)) (m t : ℕ) (ht : 0 < t) (hm : t ≤ m)
    (hne : ∀ c ∈ g, c ≠ []) : cap (g.map List.sum) m t ≤ cap g.flatten m t := by
  simpa only [List.append_nil] using cap_partition_append g [] m t ht hm hne

#print axioms cap_partition

end GLT
