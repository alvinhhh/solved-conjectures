import PivotCap

namespace GLT

theorem active_expand (m t i j : ℕ) (ht : 0 < t) (hm : t ≤ m) :
    active m t i (j+1) + active m t (i+1) j = active m t i j := by
  have h : 0 < (t : ℤ) ∧ (t : ℤ) ≤ m := by omega
  have hk : ((m : ℤ) + 1 - t).toNat + t = m + 1 := by omega
  have hk' : (((m : ℤ) + 1 - t).toNat : ℚ) + t = (m : ℚ) + 1 := by
    exact_mod_cast hk
  simp only [active, ite_eq_right (not_lt.mpr hm), term, ite_eq_left h, Int.toNat_natCast,
    Nat.add_right_comm i 1 j, ← Nat.add_assoc i j 1, Nat.ascFactorial_succ]
  push_cast
  have hd : (0 : ℚ) < ((m+1).ascFactorial (i+j) : ℚ) := by positivity
  field_simp
  rw [eq_sub_of_add_eq hk']
  ring

private theorem marked_mass (b : List ℕ) (m t : ℕ) (ht : 0 < t) (hm : t ≤ m) :
    subs b (fun i j _ => active m t (i+1) j) = active m t 1 0 := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    rw [subs, ← ih]
    apply subs_congr
    intro i j _ _ _ _
    exact active_expand m t (i+1) j ht hm

private theorem mean_weight (b : List ℕ) (m t : ℕ) (ht : 0 < t) (hm : t ≤ m) :
    subs b (fun i j w => active m t i j * (w : ℚ)) = (b.sum : ℚ) * active m t 1 0 := by
  induction b with
  | nil => simp [subs]
  | cons a b ih =>
    rw [subs, List.sum_cons, Nat.cast_add, add_mul, ← ih, ← marked_mass b m t ht hm,
      ← subs_mul, ← subs_add]
    apply subs_congr
    intro i j w _ _ _
    rw [Nat.cast_add, ← active_expand m t i j ht hm]
    ring

theorem cap_small (b : List ℕ) (m t : ℕ) (ht : 0 < t) (hm : t ≤ m) (hs : b.sum ≤ t) :
    cap b m t = (b.sum : ℚ) * t / ((m : ℚ) + 1) := by
  have h : 0 < (t : ℤ) ∧ (t : ℤ) ≤ m := by omega
  have h1 : active m t 1 0 = (t : ℚ) / ((m : ℚ) + 1) := by
    simp only [active, ite_eq_right (not_lt.mpr hm), term, ite_eq_left h]
    simp [Nat.ascFactorial_succ]
  rw [mul_div_assoc, ← h1, ← mean_weight b m t ht hm]
  apply subs_congr
  intro i j w _ hw _
  rw [min_eq_right (hw.trans hs)]

private theorem full_mass (b : List ℕ) (x : ℚ) :
    subs b (fun _ j _ => if j = 0 then x else 0) = x := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    rw [subs]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    exact ih

theorem cap_boundary (b : List ℕ) (m : ℕ) :
    cap b m (m+1) = ↑(min (m+1) b.sum) := by
  refine Eq.trans ?_ (full_mass b _)
  apply subs_congr
  intro i j w _ _ hlast
  by_cases hj : j = 0
  · simp [active, hj, hlast hj]
  · simp [active, hj]

end GLT

#print axioms GLT.active_expand
#print axioms GLT.cap_small
#print axioms GLT.cap_boundary
