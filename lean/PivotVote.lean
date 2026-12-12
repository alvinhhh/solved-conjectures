import PivotPartition
import PivotSandwich

/-!
The list g stores one list of fragments per original voter. Thus
g.map List.sum records all original weights, and g.flatten records
all new labels, including any marked voters of weight one.
-/
namespace GLT

theorem conserved_total (g : List (List ℕ)) : (g.map List.sum).sum = g.flatten.sum := by
  induction g with
  | nil => rfl
  | cons c g ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append, ih]

private theorem group_positive (g : List (List ℕ)) (hne : ∀ c ∈ g, c ≠ [])
    (hb : ∀ a ∈ g.flatten, 0 < a) : ∀ a ∈ g.map List.sum, 0 < a := by
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  cases c with
  | nil => exact (hne [] hc rfl).elim
  | cons x xs =>
    have h := hb x (List.mem_flatten.mpr ⟨x::xs,hc,by simp⟩)
    rw [List.sum_cons]
    omega

private theorem low_quota (g : List (List ℕ)) (m : ℕ) (T : ℤ) (hne : ∀ c ∈ g, c ≠ [])
    (hb : ∀ a ∈ g.flatten, 0 < a) (ht : 0 < T) (hl : T ≤ m) :
    1 - score (g.map List.sum) m T ≤ 2 * (1 - score g.flatten m T) := by
  let t := T.toNat
  have ht' : 0 < t := by unfold t; omega
  have hle : t ≤ m := by unfold t; omega
  have h₁ := (cap_sandwich (g.map List.sum) m t (group_positive g hne hb)
    ht' (by omega) (by omega)).1
  have h₂ := (cap_sandwich g.flatten m t hb ht' (by omega) (by omega)).2
  have h := h₁.trans ((cap_partition g m t ht' hle hne).trans h₂)
  rw [show (t:ℤ) = T by unfold t; omega] at h
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < t by exact_mod_cast ht')
  linarith

/-- Simultaneous splitting with a common quota, including marked singletons. -/
theorem positive_splitting (g : List (List ℕ)) (m : ℕ) (T : ℤ)
    (hne : ∀ c ∈ g, c ≠ []) (hb : ∀ a ∈ g.flatten, 0 < a)
    (ht : 0 < T) (hu : T ≤ (m:ℤ)+g.flatten.sum) :
    markedShapley (g.map List.sum) m T ≤ 2 * markedShapley g.flatten m T := by
  have hA : T ≤ (m:ℤ)+(g.map List.sum).sum := by rw [conserved_total]; exact hu
  rw [marked_eq_complement _ _ _ ht hA, marked_eq_complement _ _ _ ht hu,
    ← score_eq_shapley, ← score_eq_shapley]
  by_cases hl : T ≤ m
  · exact low_quota g m T hne hb ht hl
  by_cases h : T ≤ (g.flatten.sum:ℤ)
  · have hh := half_boundary g.flatten m T hb (by omega) h
    linarith [score_nonneg (g.map List.sum) m T]
  rw [← score_reflect (g.map List.sum) m T, ← score_reflect g.flatten m T,
    conserved_total]
  exact low_quota g m _ hne hb (by omega) (by omega)

#print axioms GLT.positive_splitting
end GLT
