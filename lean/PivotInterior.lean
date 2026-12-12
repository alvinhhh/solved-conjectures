import PivotDefs

namespace GLT

private def rise (n k : ℕ) : ℚ := n.ascFactorial k

private theorem rise_eq (n k : ℕ) : rise n k = (n.ascFactorial k : ℚ) := rfl

private theorem rise_last (n k : ℕ) : rise n (k+1) = (n + (k:ℚ)) * rise n k := by
  simp [rise, Nat.ascFactorial_succ]

private theorem rise_first (n k : ℕ) (hn : 0 < (n : ℚ)) :
    rise (n+1) k = (n + (k:ℚ)) * rise n k / n := by
  apply (eq_div_iff hn.ne').mpr
  rw [mul_comm]
  unfold rise
  exact_mod_cast Nat.succ_ascFactorial n k

private theorem rise_pos (m k : ℕ) : 0 < rise (m+1) k := by
  unfold rise
  exact_mod_cast Nat.ascFactorial_pos m k

private theorem rise_nonneg (n k : ℕ) : 0 ≤ rise n k := by
  unfold rise
  positivity

private theorem term_dummy (m i j : ℕ) (u : ℤ) :
    term m i (j+1) u + term m (i+1) j u = term m i j u := by
  by_cases hu : 0 < u ∧ u ≤ m
  · let v := (m:ℤ)+1-u
    have hs : ((m+1:ℕ):ℚ) = (u.toNat : ℚ) + (v.toNat : ℚ) := by
      exact_mod_cast (show m+1 = u.toNat + v.toNat by dsimp [v]; omega)
    simp only [term, ite_eq_left hu, ← rise_eq, Nat.add_right_comm i 1 j, ← Nat.add_assoc i j 1,
      rise_last]
    have h : 0 < ((m+1:ℕ):ℚ) + ((i+j:ℕ):ℚ) := by positivity
    have hd := rise_pos m (i+j)
    field_simp
    rw [hs, Nat.cast_add]
    dsimp [v]
    ring
  · simp [term, hu]

private theorem transfer_ineq (u v i j a b d : ℚ)
    (hu : 0 < u) (hv : 0 < v) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) :
    (i+j) * (a*b/d) ≤
      j * (a * ((v+j)*b/v) / ((u+v+(i+j))*d/(u+v))) +
      i * (((u+i)*a/u) * b / ((u+v+(i+j))*d/(u+v))) := by
  field_simp
  linear_combination a * b * sq_nonneg (i*v-j*u)

private theorem term_transfer (m i j : ℕ) (u : ℤ) :
    (i+(j:ℚ)) * term m i j u ≤
      j * term (m+1) i j u + i * term (m+1) i j (u+1) := by
  by_cases hu : 0 < u ∧ u ≤ m
  · let v := (m:ℤ)+1-u
    have hs : ((m+1:ℕ):ℚ) = (u.toNat : ℚ) + (v.toNat : ℚ) := by
      exact_mod_cast (show m+1 = u.toNat + v.toNat by dsimp [v]; omega)
    have hu' : 0 < (u.toNat:ℚ) := by exact_mod_cast (show 0 < u.toNat by omega)
    have hv' : 0 < (v.toNat:ℚ) := by exact_mod_cast (show 0 < v.toNat by dsimp [v]; omega)
    have hM : 0 < ((m+1:ℕ):ℚ) := by positivity
    have h1 : 0 < u ∧ u ≤ ((m+1:ℕ):ℤ) := by omega
    have h2 : 0 < u+1 ∧ u+1 ≤ ((m+1:ℕ):ℤ) := by omega
    have e1 : (((m+1:ℕ):ℤ)+1-u).toNat = v.toNat + 1 := by dsimp [v]; omega
    have e2 : (((m+1:ℕ):ℤ)+1-(u+1)).toNat = v.toNat := by dsimp [v]; omega
    have e3 : (u+1).toNat = u.toNat+1 := by omega
    simp only [term, ite_eq_left hu, ite_eq_left h1, ite_eq_left h2, e1, e2, e3, ← rise_eq]
    rw [rise_first v.toNat j hv', rise_first u.toNat i hu', rise_first (m+1) (i+j) hM,
      hs, Nat.cast_add i j]
    exact transfer_ineq _ _ _ _ _ _ _ hu' hv' (by positivity) (by positivity)
      (rise_nonneg _ _) (rise_nonneg _ _) (rise_pos _ _)
  · rw [show term m i j u = 0 by simp [term, hu], mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (term_nonneg ..))
      (mul_nonneg (by positivity) (term_nonneg ..))


private theorem delete_dummy (p q : List ℕ) (f : ℕ → ℕ → ℕ → ℚ)
    (hf : ∀ i j w, f i (j+1) w + f (i+1) j w = f i j w) :
    subs (p ++ 0 :: q) f = subs (p ++ q) f := by
  induction p generalizing f with
  | nil =>
    simp only [List.nil_append, subs, Nat.add_zero]
    apply subs_congr
    intro i j w _ _ _
    exact hf i j w
  | cons a p ih =>
    simp only [List.cons_append, subs]
    apply ih
    intro i j w
    rw [add_add_add_comm, hf i (j+1) w, hf (i+1) j (w+a)]

/-- Sum the bounds for reducing one weight at each possible position.
The signed argument lets us account for the empty preceding set with multiplicity zero. -/
private theorem transfer_sum {C : ℚ} (b : List ℕ) (f : ℕ → ℕ → ℤ → ℚ)
    (hb : ∀ a ∈ b, 0 < a)
    (h : ∀ (p : List ℕ) (a : ℕ) (q : List ℕ), b = p ++ a :: q →
      subs (p ++ (a-1) :: q) (fun i j w => f i j w) ≤ C) :
    subs b (fun i j w => j * f i j w + i * f i j ((w:ℤ)-1)) ≤ (b.length:ℚ) * (C) := by
  induction b generalizing f with
  | nil => simp [subs]
  | cons a b ih =>
    have ha := hb a (by simp)
    have h₁ := h [] a b rfl
    simp only [List.nil_append, subs, Nat.cast_add] at h₁
    have h₂ := ih (fun i j w => f i (j+1) w + f (i+1) j (w+a))
      (fun x hx => hb x (List.mem_cons_of_mem a hx)) (by
        intro p x q he
        have hp := h (a :: p) x q (by rw [he]; rfl)
        simpa only [List.cons_append, subs, Nat.cast_add] using hp)
    have h₃ := add_le_add h₁ h₂
    rw [← subs_add] at h₃
    rw [subs, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm
      ((b.length:ℚ) * (C))]
    refine le_trans (le_of_eq ?_) h₃
    apply subs_congr
    intro i j w _ _ _
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub ha]
    rw [show (w:ℤ) + ((a:ℤ)-1) = (w:ℤ) + a - 1 by omega,
      show (w:ℤ) - 1 + a = (w:ℤ) + a - 1 by omega]
    ring

theorem interior (C : ℚ) (b : List ℕ) (m : ℕ) (T : ℤ) (hb : ∀ a ∈ b, 0 < a)
    (hl : (m:ℤ)+1 < T) (hu : T < (b.sum:ℤ))
    (ih : ∀ c : List ℕ, (∀ a ∈ c, 0 < a) → c.sum+1 = b.sum → score c (m+1) T ≤ C) :
    score b m T ≤ C := by
  have hn : 0 < (b.length:ℚ) := by
    cases b with
    | nil => simp at hu; omega
    | cons => simp only [List.length_cons]; positivity
  apply le_of_mul_le_mul_left _ hn
  unfold score
  rw [← subs_mul]
  refine le_trans ?_ (transfer_sum b (fun i j w => term (m+1) i j (T-w)) hb ?_)
  · apply subs_mono
    intro i j w hlen _ _
    rw [← hlen, Nat.cast_add, show T-((w:ℤ)-1) = T-w+1 by omega]
    exact term_transfer m i j (T-w)
  · intro p a q he
    subst b
    simp only [List.forall_mem_append, List.forall_mem_cons] at hb
    by_cases ha : a = 1
    · subst a
      rw [show 1-1 = (0:ℕ) by rfl, delete_dummy p q _ (fun i j w => term_dummy (m+1) i j (T-w))]
      apply ih
      · exact List.forall_mem_append.mpr ⟨hb.1, hb.2.2⟩
      · simp only [List.sum_append, List.sum_cons]
        omega
    · apply ih
      · simp only [List.forall_mem_append, List.forall_mem_cons]
        exact ⟨hb.1, by omega, hb.2.2⟩
      · simp only [List.sum_append, List.sum_cons]
        omega

end GLT

#print axioms GLT.interior
