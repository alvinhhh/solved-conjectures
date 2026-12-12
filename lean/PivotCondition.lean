import PivotCap

/-!
Condition on the last labelled voter until only t-1 units remain.
The unit pivot probability and the expected capped weight satisfy the
same recursion. Their linear inequalities can therefore be checked at
the boundary, with the empty marked list treated separately.
-/
namespace GLT

private theorem asc_start (n k : ℕ) :
    n.ascFactorial (k+1) = n * (n+1).ascFactorial k := by
  exact (Nat.succ_ascFactorial n k).symm

-- Count each labelled deletion by choosing one of the j marked successors.
private theorem delete_successors (b : List ℕ) (f : ℕ → ℕ → ℕ → ℚ) (C : ℚ)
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

private theorem drop_successor (m i j : ℕ) (u : ℤ) (hm : 0 < m) :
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
          ← Nat.add_assoc i j 1, asc_start x j, asc_start m (i+j)]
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

private theorem ratio_first (m i : ℕ) :
    ((m:ℚ)+i) * (m.ascFactorial i : ℚ) =
      (m:ℚ) * ((m+1).ascFactorial i : ℚ) := by
  have h := asc_start m i
  rw [Nat.ascFactorial_succ] at h
  exact_mod_cast h

private theorem no_successors (m i : ℕ) (u : ℤ) (hm : 0 < m) (hu : u < m) :
    ((m:ℚ)+i) * term m i 0 u = (m:ℚ) * term (m-1) i 0 u := by
  by_cases h : 0 < u
  · have h₁ : 0 < (m:ℚ) := by exact_mod_cast hm
    have h₂ : 0 < (m.ascFactorial i : ℚ) := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact_mod_cast Nat.ascFactorial_pos n i
    have h₃ : 0 < ((m+1).ascFactorial i : ℚ) := by
      exact_mod_cast Nat.ascFactorial_pos m i
    simp only [term, ite_eq_left (show 0<u ∧ u≤m by omega),
      ite_eq_left (show 0<u ∧ u≤((m-1:ℕ):ℤ) by omega), Nat.ascFactorial_zero,
      Nat.cast_one, mul_one, Nat.add_zero, Nat.sub_add_cancel hm]
    field_simp
    linear_combination (u.toNat.ascFactorial i : ℚ) * ratio_first m i
  · simp [term,h]

private theorem active_last (m t i j : ℕ) (ht : 0 < t) (hle : t ≤ m) :
    ((m:ℚ)+i+j) * active m t i j =
      (m:ℚ) * active (m-1) t i j + (j:ℚ) * active m t i (j-1) := by
  have hm : 0 < m := by omega
  simp only [active, ite_eq_right (show ¬m < t by omega)]
  cases j with
  | succ j =>
    have h : (if m-1<t then (if j+1=0 then (1:ℚ) else 0)
        else term (m-1) i (j+1) t) = term (m-1) i (j+1) t := by
      by_cases h : m-1 < t
      · simp [h,term,show ¬(t:ℤ) ≤ ((m-1:ℕ):ℤ) by omega]
      · simp [h]
    rw [h]
    exact drop_successor m i j t hm
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_mul, ↓reduceIte]
    by_cases h : m-1 < t
    · have heq : t = m := by omega
      subst t
      simp only [ite_eq_left h, mul_one, term, ite_eq_left (show 0<(m:ℤ) ∧ (m:ℤ)≤m by omega),
        Int.toNat_natCast, Nat.ascFactorial_zero, Nat.cast_one, Nat.add_zero]
      have h₃ : 0 < ((m+1).ascFactorial i : ℚ) := by exact_mod_cast Nat.ascFactorial_pos m i
      rw [← mul_div_assoc, div_eq_iff h₃.ne']
      exact ratio_first m i
    · rw [ite_eq_right h]
      exact no_successors m i t hm (by omega)

private def mix (u v : ℚ) (m t i j w : ℕ) : ℚ :=
  u * term m i j ((t:ℤ)-w) + v * (active m t i j * (min t w : ℕ))

private theorem mix_eq (u v : ℚ) (b : List ℕ) (m t : ℕ) :
    subs b (mix u v m t) = u * score b m t + v * cap b m t := by
  unfold mix score cap
  rw [subs_add, subs_mul, subs_mul]

/-- The last voter recurrence for any linear combination of the two statistics. -/
theorem condition_last (u v C : ℚ) (b : List ℕ) (m t : ℕ)
    (ht : 0 < t) (hle : t ≤ m) (hb : 0 < b.sum)
    (hu : u * score b (m-1) t + v * cap b (m-1) t ≤ C)
    (hd : ∀ (a : ℕ) (c : List ℕ), b.Perm (a :: c) →
      u * score c m t + v * cap c m t ≤ C) :
    u * score b m t + v * cap b m t ≤ C := by
  have hm : 0 < m := by omega
  have hdel := delete_successors b (mix u v m t) C (by
    intro a c h
    rw [mix_eq]
    exact hd a c h)
  rw [← mix_eq] at hu ⊢
  have hp : (0:ℚ) < (m:ℚ) + b.length := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [add_mul (m:ℚ) _ C]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)) hdel)
  rw [← subs_mul, ← subs_mul, ← subs_add]
  apply subs_congr
  intro i j w hlen _ hlast
  rw [← hlen, Nat.cast_add, ← add_assoc]
  have hterm : ((m:ℚ)+i+j) * term m i j ((t:ℤ)-w) =
      (m:ℚ) * term (m-1) i j ((t:ℤ)-w) + (j:ℚ) * term m i (j-1) ((t:ℤ)-w) := by
    cases j with
    | zero =>
      have hw := hlast rfl
      simp only [Nat.cast_zero, add_zero, zero_mul]
      exact no_successors m i _ hm (by omega)
    | succ j => exact drop_successor m i j _ hm
  unfold mix
  linear_combination u * hterm + v * (min t w : ℕ) * (active_last m t i j ht hle)

#print axioms GLT.condition_last
end GLT
