import PivotPower

namespace GLT

private theorem asc_head (n k : ℕ) :
    n.ascFactorial (k+1) = n * (n+1).ascFactorial k := by
  induction k with
  | zero => simp [Nat.ascFactorial_succ]
  | succ k ih =>
    rw [Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ (n:=n+1) (k:=k)]
    ring

private theorem term_unit (m i j : ℕ) (u : ℤ) :
    term m i (j+1) u + term m (i+1) j (u-1) =
      ((m:ℚ) / ((m:ℚ) + 1)) * term (m+1) i j u := by
  by_cases h : 0 < u ∧ u ≤ ((m+1:ℕ):ℤ)
  · have ha : term m i (j+1) u =
        (u.toNat.ascFactorial i : ℚ) *
          (((m:ℤ)+1-u).toNat.ascFactorial (j+1) : ℚ) /
          (((m+1).ascFactorial (i+(j+1))) : ℚ) := by
      unfold term
      split
      · rfl
      · simp [show ((m:ℤ)+1-u).toNat = 0 by omega, asc_head]
    have hb : term m (i+1) j (u-1) =
        ((u-1).toNat.ascFactorial (i+1) : ℚ) *
          (((m:ℤ)+1-(u-1)).toNat.ascFactorial j : ℚ) /
          (((m+1).ascFactorial (i+1+j)) : ℚ) := by
      unfold term
      split
      · rfl
      · simp [show (u-1).toNat = 0 by omega, asc_head]
    have hsum : (((m:ℤ)+1-u).toNat : ℚ) + ((u-1).toNat : ℚ) = m := by
      exact_mod_cast (show ((m:ℤ)+1-u).toNat + (u-1).toNat = m by omega)
    rw [ha, hb, term, ite_eq_left h,
      show i+(j+1) = i+j+1 by omega, show i+1+j = i+j+1 by omega]
    simp only [asc_head,
      show (u-1).toNat+1 = u.toNat by omega,
      show ((m:ℤ)+1-u).toNat+1 = (((m+1:ℕ):ℤ)+1-u).toNat by omega,
      show ((m:ℤ)+1-(u-1)).toNat = (((m+1:ℕ):ℤ)+1-u).toNat by omega]
    push_cast
    have hd : (0 : ℚ) < ((m+1+1).ascFactorial (i+j) : ℚ) := by positivity
    field_simp
    rw [eq_sub_of_add_eq hsum]
    ring
  · simp only [term, ite_eq_right h, ite_eq_right (show ¬ (0 < u ∧ u ≤ (m : ℤ)) by omega),
      ite_eq_right (show ¬ (0 < u-1 ∧ u-1 ≤ (m : ℤ)) by omega), add_zero, mul_zero]

private theorem score_unit (b : List ℕ) (m : ℕ) (T : ℤ) :
    score (1 :: b) m T = ((m:ℚ) / ((m:ℚ)+1)) * score b (m+1) T := by
  rw [score, score, subs, ← subs_mul]
  apply subs_congr
  intro i j w _ _ _
  rw [show T - ((w+1:ℕ):ℤ) = T - w - 1 by omega]
  exact term_unit m i j _

private theorem score_units (k m : ℕ) (T : ℤ) (ht : 0 < T) (hu : T ≤ (m:ℤ)+k) :
    score (List.replicate k 1) m T = (m:ℚ) / ((m:ℚ)+k) := by
  induction k generalizing m with
  | zero =>
    have hm : (m:ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have h : 0 < T ∧ T ≤ (m:ℤ) := by omega
    simp only [List.replicate_zero, score, subs, Nat.cast_zero, sub_zero, term, ite_eq_left h]
    simp [hm]
  | succ k ih =>
    rw [List.replicate_succ, score_unit, ih (m+1) (by omega)]
    push_cast
    rw [show (m:ℚ)+1+k = m+(k+1) by ring]
    have h : (0 : ℚ) < (m:ℚ) + (k+1) := by positivity
    field_simp

/-- A single mark of weight k always pivots against k−1 units at quota k. -/
theorem sharp_original (k : ℕ) (hk : 1 ≤ k) :
    markedShapley [k] (k-1) k = 1 := by
  rw [marked_eq_complement _ _ _ (by omega) (by rw [List.sum_singleton]; omega), ← score_eq_shapley]
  simp only [score, subs, Nat.cast_zero, zero_add, sub_zero, sub_self, term,
    ite_eq_right (show ¬ (0 < (k:ℤ) ∧ (k:ℤ) ≤ ((k-1:ℕ):ℤ)) by omega),
    ite_eq_right (show ¬ (0 < (0:ℤ) ∧ (0:ℤ) ≤ ((k-1:ℕ):ℤ)) by omega)]

/-- Splitting into k units gives the exact share of the k marked voters. -/
theorem sharp_split (k : ℕ) (hk : 1 ≤ k) :
    markedShapley (List.replicate k 1) (k-1) k = (k:ℚ) / (2*k-1) := by
  have hs : (List.replicate k (1:ℕ)).sum = k := by simp
  have hd : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℚ) < 2*k-1 := by linarith
  rw [marked_eq_complement _ _ _ (by omega) (by rw [hs]; omega), ← score_eq_shapley,
    score_units _ _ _ (by omega) (by omega), Nat.cast_sub hk, Nat.cast_one,
    show (k:ℚ)-1+k = 2*k-1 by ring]
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hp.ne']
  ring

/-- Original power divided by the aggregate power after splitting. -/
theorem sharp_ratio (k : ℕ) (hk : 1 ≤ k) :
    markedShapley [k] (k-1) k / markedShapley (List.replicate k 1) (k-1) k =
      2 - 1 / (k:ℚ) := by
  have hp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [sharp_original k hk, sharp_split k hk, one_div, inv_div]
  field_simp

/-- Every rational constant below two fails for some single-mark split. -/
theorem sharp_constant (c : ℚ) (hc : c < 2) :
    ∃ k : ℕ, 1 ≤ k ∧ c <
      markedShapley [k] (k-1) k / markedShapley (List.replicate k 1) (k-1) k := by
  let q : ℚ := 1 / (2-c)
  let k := q.num.toNat + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have hp : (0:ℚ) < k := by exact_mod_cast hk
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hq : q < k := by
    rw [← Rat.num_div_den q, div_lt_iff₀ (by linarith : (0:ℚ) < q.den)]
    have hn : (q.num:ℚ) < k := by
      exact_mod_cast (show q.num < (k:ℤ) by unfold k; omega)
    exact hn.trans_le (le_mul_of_one_le_right hp.le hd)
  refine ⟨k, hk, ?_⟩
  rw [sharp_ratio k hk]
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp hq
  have hs : 1 / (k:ℚ) < 2 - c := (div_lt_iff₀ hp).mpr (by rwa [mul_comm])
  linarith

end GLT

#print axioms GLT.sharp_original
#print axioms GLT.sharp_split
#print axioms GLT.sharp_ratio

#print axioms GLT.sharp_constant
