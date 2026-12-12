import CycleDef
namespace GLT

/-- Difference in the initial index for each marked player outside the prefix. -/
private def gap (m i : ℕ) : ℕ → ℤ → ℚ
  | 0, t => cycle [] m i t
  | j+1, t => gap m i j t - gap m (i+1) j t

private lemma subs_minus (b : List ℕ) (f g : ℕ → ℕ → ℕ → ℚ) :
    subs b (fun i j w => f i j w - g i j w) = subs b f - subs b g := by
  induction b generalizing f g with
  | nil => rfl
  | cons a b ih =>
    rw [subs,subs,subs,← ih]
    apply subs_congr
    intros
    ring

private lemma cycle_subsets (b : List ℕ) (m l : ℕ) (t : ℤ) :
    cycle b m l t = subs b (fun i j w => gap m (l+i) j (t-w)) := by
  induction b generalizing l t with
  | nil => simp [subs,gap]
  | cons a b ih =>
    rw [cycle_cons,subs,ih,ih,ih,← subs_minus,← subs_add]
    apply subs_congr
    intro i j w _ _ _
    rw [show l+1+i=l+i+1 by omega,show l+(i+1)=l+i+1 by omega,
        show t-a-w=t-↑(w+a) by omega,gap]

private lemma cycle_start (m i : ℕ) (t : ℤ) (hm : 0<m) (ht : t < (m:ℤ)) :
    (m:ℚ) * gap m i 1 t = term m i 0 (t+1) := by
  simp only [gap,cycle_nil_sub,term,Nat.add_zero,Nat.ascFactorial_zero,Nat.cast_one,mul_one]
  by_cases h : 0 ≤ t
  · rw [ite_eq_left h,ite_eq_left (by omega),
        show (t+1).toNat=t.toNat+1 by omega,
        Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_factorial_mul_choose,
        Nat.cast_mul,Nat.cast_mul]
    have hq := Nat.choose_mul_succ_eq (m-1+i) i
    rw [show m-1+i+1=m+i by omega,show m+i-i=m by omega] at hq
    have e : (Nat.choose (m-1+i) i : ℚ)*(m+i:ℚ) = (Nat.choose (m+i) i : ℚ)*m :=
      by exact_mod_cast hq
    have p := Nat.choose_pos (by omega : i ≤ m-1+i)
    have q := Nat.choose_pos (by omega : i ≤ m+i)
    have hi := Nat.factorial_pos i
    field_simp
    rw [mul_assoc,mul_assoc,e]
    ring
  · rw [ite_eq_right h,ite_eq_right (by omega)]
    simp

private lemma term_gap (m i j : ℕ) (u : ℤ) :
    term m i j u - term m (i+1) j u = term m i (j+1) u := by
  unfold term
  by_cases h : 0 < u ∧ u ≤ m
  · simp only [ite_eq_left h, show i+1+j=i+j+1 by omega,
      show i+(j+1)=i+j+1 by omega,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hu : (u.toNat:ℚ) + (((m:ℤ)+1-u).toNat:ℚ) = (m:ℚ)+1 := by
      exact_mod_cast (show u.toNat + ((m:ℤ)+1-u).toNat = m+1 by omega)
    have hd := Nat.ascFactorial_pos m (i+j)
    field_simp
    rw [show (((m:ℤ)+1-u).toNat:ℚ) = (m:ℚ)+1-u.toNat by linarith]
    ring
  · simp [h]

private lemma gap_term (m i j : ℕ) (t : ℤ) (hm : 0<m) (ht : t < (m:ℤ)) :
    (m:ℚ) * gap m i (j+1) t = term m i j (t+1) := by
  induction j generalizing i with
  | zero => exact cycle_start m i t hm ht
  | succ j ih =>
    rw [gap, mul_sub,ih,ih,term_gap]

private lemma weighted_term (m i j : ℕ) (u : ℤ) :
    term m i j (u+1) =
    term m i (j+1) (u+1) * ((m:ℚ)+i+↑(j+1)) / ((m:ℚ) - 1 - u + ↑(j+1)) := by
  unfold term
  by_cases h : 0 < u+1 ∧ u+1 ≤ m
  · have hmu : (0:ℚ) < m - (u:ℚ) := by
      rw [sub_pos]
      exact_mod_cast (show u < (m:ℤ) by omega)
    have e : ((((m:ℤ)+1-(u+1)).toNat):ℚ) = (m:ℚ) - u := by
      exact_mod_cast (show (((m:ℤ)+1-(u+1)).toNat:ℤ)=(m:ℤ)-u by omega)
    simp only [ite_eq_left h,show i+(j+1)=i+j+1 by omega,
      Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,e]
    have hd := Nat.ascFactorial_pos m (i+j)
    rw [show (m:ℚ)-1-u+(j+1)=(m:ℚ)-u+j by ring,
        show (m:ℚ)+i+(j+1)=(m:ℚ)+1+(i+j) by ring]
    field_simp
  · simp [h]

theorem cycle_expansion (b : List ℕ) (m : ℕ) (t : ℤ) (hm : 0<m)
    (ht : t < (b.sum:ℤ)) (htm : t < (m:ℤ)) :
    (m:ℚ) * cycle b m 0 t = subs b (fun i j w => term m i j (t - w + 1) *
      ((m:ℚ)+i+j) / ((m:ℚ) - 1 - ((t-w:ℤ):ℚ) + j)) := by
  rw [cycle_subsets,← subs_mul]
  apply subs_congr
  intro i j w _ _ hlast
  rw [Nat.zero_add]
  cases j with
  | zero =>
    have h : t-w < 0 := by have := hlast rfl; omega
    rw [gap,cycle_nil_neg m i _ h,term,ite_eq_right (by omega)]
    simp
  | succ j =>
    rw [gap_term m i j _ hm (by omega)]
    exact weighted_term m i j (t-w)

#print axioms cycle_expansion
end GLT
