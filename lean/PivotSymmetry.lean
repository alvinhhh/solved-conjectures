import PivotDefs

namespace GLT

theorem subs_reverse (b : List ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    subs b f = subs b (fun i j w => f j i (b.sum-w)) := by
  induction b generalizing f with
  | nil => simp [subs]
  | cons a b ih =>
    rw [subs,subs,ih]
    apply subs_congr
    intro i j w _ hw _
    rw [List.sum_cons, show a+b.sum-(w+a)=b.sum-w by omega,
        show a+b.sum-w=b.sum-w+a by omega, add_comm]

theorem term_reverse (m i j : ℕ) (u : ℤ) :
    term m j i ((m:ℤ)+1-u) = term m i j u := by
  unfold term
  rw [show (m:ℤ)+1-((m:ℤ)+1-u)=u by omega,Nat.add_comm j i]
  split_ifs <;> first | omega | ring

theorem score_reflect (b : List ℕ) (m : ℕ) (T : ℤ) :
    score b m ((m:ℤ)+b.sum+1-T) = score b m T := by
  unfold score
  rw [subs_reverse]
  apply subs_congr
  intro i j w _ hw _
  rw [show (m:ℤ)+b.sum+1-T-↑(b.sum-w)=(m:ℤ)+1-(T-w) by omega, term_reverse]

private theorem subs_permuted {b c : List ℕ} (h : b.Perm c) (f : ℕ → ℕ → ℕ → ℚ) :
    subs b f = subs c f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih =>
    rw [subs,subs]
    exact ih _
  | swap a b c =>
    simp only [subs]
    apply subs_congr
    intro i j w _ _ _
    rw [show w+a+b=w+b+a by omega]
    ring
  | trans _ _ ih1 ih2 => exact (ih1 _).trans (ih2 _)

theorem score_perm {b c : List ℕ} (h : b.Perm c) (m : ℕ) (T : ℤ) :
    score b m T = score c m T := subs_permuted h _

private theorem subs_empty_value (b : List ℕ) : subs b (fun _ _ _ => 0) = 0 := by
  induction b with
  | nil => rfl
  | cons a b ih => simpa only [subs,add_zero] using ih

theorem score_zero (b : List ℕ) (T : ℤ) : score b 0 T = 0 := by
  rw [score,← subs_empty_value b]
  apply subs_congr
  intro i j w _ _ _
  rw [term,ite_eq_right (by omega)]

#print axioms score_reflect
#print axioms score_perm
#print axioms score_zero
end GLT
