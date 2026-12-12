import PivotPower

namespace GLT

private theorem term_dummy (m i j : ℕ) (u : ℤ) :
    term m i (j+1) u + term m (i+1) j u = term m i j u := by
  by_cases hu : 0 < u ∧ u ≤ m
  · have hs : (((m:ℤ)+1-u).toNat : ℚ) + u.toNat = (m:ℚ)+1 := by
      exact_mod_cast (show ((m:ℤ)+1-u).toNat + u.toNat = m+1 by omega)
    simp only [term, ite_eq_left hu, Nat.add_right_comm i 1 j, ← Nat.add_assoc i j 1,
      Nat.ascFactorial_succ]
    push_cast
    have hd : 0 < ((m+1).ascFactorial (i+j) : ℚ) := by positivity
    field_simp
    rw [eq_sub_of_add_eq hs]
    ring
  · simp [term, hu]

private theorem score_dummy (b : List ℕ) (m : ℕ) (T : ℤ) :
    score (0 :: b) m T = score b m T := by
  rw [score, score, subs]
  apply subs_congr
  intro i j w _ _ _
  exact term_dummy m i j (T-w)

private def positiveParts (b : List ℕ) : List ℕ := b.filter (fun a => decide (0 < a))

private theorem sum_positiveParts (b : List ℕ) : (positiveParts b).sum = b.sum := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    cases x <;> simp [positiveParts] at ih ⊢ <;> exact ih

private theorem score_positiveParts (a b : List ℕ) (m : ℕ) (T : ℤ) :
    score (a ++ positiveParts b) m T = score (a ++ b) m T := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih =>
    cases x with
    | zero =>
      change score (a ++ positiveParts b) m T = _
      rw [ih, score_perm (List.perm_middle (l₁ := a) (l₂ := b) (a := 0)) m T, score_dummy]
    | succ x =>
      simpa [positiveParts] using ih (a ++ [x+1])

/-- Zero-weight fragments can be deleted within each group of positive total weight. -/
theorem allow_dummy (h : ∀ (g : List (List ℕ)) (m : ℕ) (T : ℤ),
    (∀ c ∈ g, c ≠ []) → (∀ a ∈ g.flatten, 0 < a) → 0 < T →
    T ≤ (m:ℤ)+g.flatten.sum →
    markedShapley (g.map List.sum) m T ≤ 2 * markedShapley g.flatten m T)
    (g : List (List ℕ)) (m : ℕ) (T : ℤ) (hg : ∀ c ∈ g, 0 < c.sum)
    (ht : 0 < T) (hu : T ≤ (m:ℤ)+g.flatten.sum) :
    markedShapley (g.map List.sum) m T ≤ 2 * markedShapley g.flatten m T := by
  have hne : ∀ c ∈ g.map positiveParts, c ≠ [] := by
    intro c hc he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have hpos := hg b hb
    rw [← sum_positiveParts b, he, List.sum_nil] at hpos
    exact lt_irrefl _ hpos
  have hflat : (g.map positiveParts).flatten = positiveParts g.flatten :=
    List.filter_flatten.symm
  have hpos : ∀ a ∈ (g.map positiveParts).flatten, 0 < a := by
    rw [hflat]
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  have hu' : T ≤ (m:ℤ)+(g.map positiveParts).flatten.sum := by
    rwa [hflat, sum_positiveParts]
  have hmap : (g.map positiveParts).map List.sum = g.map List.sum := by
    rw [List.map_map]
    exact List.map_congr_left (fun b _ => sum_positiveParts b)
  have he : markedShapley (g.map positiveParts).flatten m T = markedShapley g.flatten m T := by
    rw [marked_eq_complement _ _ _ ht hu', marked_eq_complement _ _ _ ht hu, hflat,
      ← score_eq_shapley, ← score_eq_shapley]
    congr 1
    exact score_positiveParts [] g.flatten m T
  simpa only [hmap, he] using h _ m T hne hpos ht hu'

#print axioms allow_dummy

end GLT
