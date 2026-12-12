import PivotDefinition
import PivotInterior
import PivotLast
import PivotSplit

/-!
An upper bound on the total Shapley–Shubik power of the unit voters when
the quota exceeds their number and is at most the other voters' total.
-/
namespace GLT

private theorem length_bound (b : List ℕ) (hb : ∀ a ∈ b, 0 < a) : b.length ≤ b.sum := by
  induction b with
  | nil => simp
  | cons a b ih =>
    simp only [List.forall_mem_cons] at hb
    have := ih hb.2
    rw [List.sum_cons, List.length_cons]
    omega

private theorem score_bound_cap (b : List ℕ) (m : ℕ) (T : ℤ) (N : ℕ)
    (hc : m + b.sum ≤ N+1) (hb : ∀ a ∈ b, 0 < a)
    (hl : (m:ℤ) < T) (hu : T ≤ (b.sum:ℤ)) :
    score b m T ≤ fraction N / 2 := by
  by_cases hm : m = 0
  · subst m
    rw [score_zero]
    unfold fraction
    positivity
  have hp : 0 < m := by omega
  by_cases him : (m:ℤ)+1 < T ∧ T < (b.sum:ℤ)
  · apply interior (fraction N / 2) b m T hb him.1 him.2
    intro c hc₁ hs
    exact score_bound_cap c (m+1) T N (by omega) hc₁ (by omega) (by omega)
  have he : score b m T = score b m ((m:ℤ)+1) := by
    rcases (show T = (m:ℤ)+1 ∨ T = (b.sum:ℤ) by omega) with rfl | ht
    · rfl
    · rw [← score_reflect b m T, show (m:ℤ)+b.sum+1-T=(m:ℤ)+1 by omega]
  rw [he]
  by_cases small : ∀ a ∈ b, a + (m+1) ≤ b.sum
  · apply last_bound (fraction N / 2) b m hp hb (by omega) small
    intro c k hc₁ hdecr hk hC
    exact score_bound_cap c k ((m:ℤ)+1) N (by omega) hc₁ (by omega) (by omega)
  · simp only [not_forall, not_le] at small
    obtain ⟨a,ha,hgt⟩ := small
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ha
    rw [score_perm (List.perm_middle (a := a) (l₁ := p) (l₂ := q)) m ((m:ℤ)+1)]
    simp only [List.sum_append, List.sum_cons] at hgt hu
    have hA : (p++q).sum ≤ m := by rw [List.sum_append]; omega
    have hT : m+1 ≤ a+(p++q).sum := by rw [List.sum_append]; omega
    refine (big_ballot a (p++q) m hp hA hT).trans ?_
    have hlen := length_bound (p ++ a::q) hb
    rw [List.length_append, List.length_cons] at hlen
    have hx : m+(p++q).length ≤ N := by rw [List.length_append]; omega
    exact div_le_div_of_nonneg_right (fraction_mono hx) (by norm_num)
termination_by (m + b.sum)^2 + b.sum
decreasing_by
  · rw [show m+1+c.sum=m+b.sum by omega]
    omega
  · have hsq := Nat.pow_le_pow_left (show k+c.sum+1 ≤ m+b.sum by omega) 2
    nlinarith

/-- A quantitative upper bound, with the endpoint quota included. -/
theorem unit_power_bound (b : List ℕ) (m : ℕ) (T : ℤ) (hb : ∀ a ∈ b, 0 < a)
    (hl : (m:ℤ) < T) (hu : T ≤ (b.sum:ℤ)) :
    let W : ℚ := m + (b.sum:ℚ)
    shapley b m T ≤ (W-1)/(2*W) := by
  intro W
  rw [← score_eq_shapley]
  refine (score_bound_cap b m T (m+b.sum-1) (by omega) hb hl hu).trans ?_
  have hw : 1 ≤ m+b.sum := by omega
  rw [fraction, Nat.cast_sub hw, Nat.cast_add, Nat.cast_one]
  unfold W
  apply le_of_eq
  rw [sub_add_cancel, div_div, mul_comm]

/-- The marked voters' aggregate pivot probability. The complement is
exact since the positive quota is reached by the end of every order. -/
theorem marked_power_bound (b : List ℕ) (m : ℕ) (T : ℤ) (hb : ∀ a ∈ b, 0 < a)
    (hl : (m:ℤ) < T) (hu : T ≤ (b.sum:ℤ)) :
    let W : ℚ := m + (b.sum:ℚ)
    (W+1)/(2*W) ≤ 1 - shapley b m T := by
  intro W
  have hp : 0 < W := by
    unfold W
    exact_mod_cast (show 0 < m+b.sum by omega)
  have he : (W+1)/(2*W) + (W-1)/(2*W) = 1 := by
    rw [← add_div]
    field_simp
    ring
  have h : shapley b m T ≤ (W-1)/(2*W) := unit_power_bound b m T hb hl hu
  linarith

/-- The strict quota range from Section 7 of Gafni, Lavi and Tennenholtz. -/
theorem marked_power_gt_half (b : List ℕ) (m : ℕ) (T : ℤ) (hb : ∀ a ∈ b, 0 < a)
    (hl : (m:ℤ) < T) (hu : T < (b.sum:ℤ)) :
    1/2 < 1 - shapley b m T := by
  refine lt_of_lt_of_le ?_ (marked_power_bound b m T hb hl hu.le)
  have hp : 0 < (m:ℚ) + b.sum := by exact_mod_cast (show 0 < m+b.sum by omega)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

#print axioms GLT.unit_power_bound
#print axioms GLT.marked_power_bound
#print axioms GLT.marked_power_gt_half
end GLT
