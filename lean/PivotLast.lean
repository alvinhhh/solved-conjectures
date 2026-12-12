import PivotDefs

namespace GLT

private theorem asc_front (n k : ℕ) :
    n.ascFactorial (k+1) = n * (n+1).ascFactorial k := by
  induction k with
  | zero => simp [Nat.ascFactorial_succ]
  | succ k ih =>
    rw [Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ (n := n+1)]
    ring

-- Count each labelled deletion by choosing one of the j marked successors.
private theorem deletions_le (b : List ℕ) (f : ℕ → ℕ → ℕ → ℚ) (C : ℚ)
    (h : ∀ (a : ℕ) (c : List ℕ), b.Perm (a :: c) → subs c f ≤ C) :
    subs b (fun i j w => (j : ℚ) * f i (j-1) w) ≤ (b.length : ℚ) * C := by
  induction b generalizing f with
  | nil => simp [subs]
  | cons a b ih =>
    let g := fun i j w => f i (j+1) w + f (i+1) j (w+a)
    have ht := ih g (by
      intro d c p
      exact h d (a :: c) ((p.cons a).trans (.swap d a c)))
    rw [subs, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ C]
    refine le_trans (le_of_eq ?_) (add_le_add (h a b (.refl _)) ht)
    rw [← subs_add]
    apply subs_congr
    intro i j w _ _ _
    cases j with
    | zero => simp
    | succ j =>
      simp only [g, Nat.succ_sub_one, Nat.cast_succ]
      ring

private theorem last_succ (m i j : ℕ) (u : ℤ) (hm : 0 < m) :
    ((m : ℚ) + i + (j+1 : ℕ)) * term m i (j+1) u =
      (m : ℚ) * term (m-1) i (j+1) u + ((j+1 : ℕ) : ℚ) * term m i j u := by
  by_cases hu : 0 < u ∧ u ≤ m
  · let x := ((m : ℤ) - u).toNat
    have hx : ((m : ℤ)+1-u).toNat = x+1 := by unfold x; omega
    have hd : (0 : ℚ) < ((m+1).ascFactorial (i+j) : ℕ) := by
      exact_mod_cast Nat.ascFactorial_pos m (i+j)
    have hunit : (m : ℚ) * term (m-1) i (j+1) u = (x : ℚ) * term m i j u := by
      by_cases h : u ≤ ((m-1 : ℕ) : ℤ)
      · have he : (((m-1 : ℕ) : ℤ)+1-u).toNat = x := by unfold x; omega
        have hm' : (0 : ℚ) < m := by exact_mod_cast hm
        unfold term
        rw [ite_eq_left ⟨hu.1, h⟩, ite_eq_left hu, he, hx, Nat.sub_add_cancel hm,
          ← Nat.add_assoc i j 1, asc_front x j, asc_front m (i+j)]
        push_cast
        field_simp
      · have hz : x = 0 := by unfold x; omega
        rw [term, ite_eq_right (by omega), hz, Nat.cast_zero, zero_mul, mul_zero]
    rw [hunit]
    unfold term
    rw [ite_eq_left hu, ite_eq_left hu, hx, ← Nat.add_assoc i j 1, Nat.ascFactorial_succ (n := x+1),
      Nat.ascFactorial_succ (n := m+1)]
    push_cast
    field_simp
    ring
  · have h : ¬ (0 < u ∧ u ≤ ((m-1 : ℕ) : ℤ)) := by omega
    simp [term, hu, h]

/-- Condition on the last voter when every marked deletion leaves the quota reachable. -/
theorem last_bound (C : ℚ) (b : List ℕ) (m : ℕ) (hm : 0 < m) (hb : ∀ a ∈ b, 0 < a)
    (hB : m+1 ≤ b.sum) (small : ∀ a ∈ b, a + (m+1) ≤ b.sum)
    (ih : ∀ (c : List ℕ) (k : ℕ), (∀ a ∈ c, 0 < a) → k+c.sum < m+b.sum →
      k ≤ m → m+1 ≤ c.sum → score c k ((m:ℤ)+1) ≤ C) :
    score b m ((m:ℤ)+1) ≤ C := by
  let f := fun i j (w : ℕ) => term m i j ((m:ℤ)+1-w)
  have hdel : subs b (fun i j w => (j : ℚ) * f i (j-1) w) ≤ (b.length : ℚ) * (C) := by
    apply deletions_le
    intro a c p
    have ha : a ∈ b := p.mem_iff.mpr (by simp)
    have hs := p.sum_eq
    rw [List.sum_cons] at hs
    have hpos := hb a ha
    have hsmall := small a ha
    exact ih c m (fun d hd => hb d (p.mem_iff.mpr (List.mem_cons_of_mem a hd)))
      (by omega) le_rfl (by omega)
  have hu := ih b (m-1) hb (by omega) (by omega) hB
  have htotal : (0 : ℚ) < (m : ℚ) + b.length := by positivity
  apply le_of_mul_le_mul_left _ htotal
  rw [add_mul (m : ℚ) _ (C)]
  refine le_trans (le_of_eq ?_)
    (add_le_add (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)) hdel)
  unfold score
  rw [← subs_mul, ← subs_mul, ← subs_add]
  apply subs_congr
  intro i j w hlen _ hlast
  cases j with
  | zero =>
    have hw := hlast rfl
    have h : ¬ 0 < (m:ℤ)+1-w := by omega
    rw [term, ite_eq_right (fun h' => h h'.1), term, ite_eq_right (fun h' => h h'.1)]
    simp
  | succ j =>
    rw [← hlen, Nat.cast_add, ← add_assoc]
    exact last_succ m i j ((m:ℤ)+1-w) hm

#print axioms last_bound

end GLT
