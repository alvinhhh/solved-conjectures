import RowsBasic

namespace TernaryRows

private theorem ab : A ≠ B := by decide
private theorem ba : B ≠ A := by decide

private theorem only_ab {l : Letter} {x : Word} (hc : (l::x).count C = 0) :
    (l = A ∨ l = B) ∧ x.count C = 0 := by
  have hn : l ≠ C := by
    intro he
    subst l
    simp at hc
  rw [List.count_cons_of_ne hn] at hc
  refine ⟨?_, hc⟩
  exact (by decide : ∀ d : Letter, d ≠ C → d = A ∨ d = B) l hn

private theorem not_ab {v w : Word} (he : Earlier (A::v) (B::w)) : False := by
  rcases List.cons_lex_cons_iff.mp he with h | ⟨h, _⟩
  · exact (by decide : ¬ A < B) h
  · exact ab h

private theorem empty_cost {x : Word} (hc : x.count C = 0) (hp : pairs B A x = 0) :
    x = run A (x.count A) ++ run B (x.count B) := by
  induction x with
  | nil => rfl
  | cons l x ih =>
    obtain ⟨hl, hc'⟩ := only_ab hc
    rcases hl with rfl | rfl
    · simp [pairs, ab] at hp
      rw [List.count_cons_self, List.count_cons_of_ne ab, run,
        List.replicate_succ, List.cons_append]
      exact congrArg (List.cons A) (ih hc' hp)
    · simp only [pairs, ite_true] at hp
      have hz : x.count A = 0 := by omega
      have ht := ih hc' (by omega)
      rw [hz] at ht
      rw [List.count_cons_of_ne ba, hz, List.count_cons_self]
      change B :: x = List.replicate (x.count B + 1) B
      rw [List.replicate_succ]
      exact congrArg (List.cons B) ht

private theorem first_b {r : ℕ} {x y z : Word} (hr : r < x.count A)
    (hc : x.count C = 0) (he : Earlier (x ++ y) (run A r ++ B :: z)) :
    ∃ j ≤ r, ∃ w : Word, x = run A j ++ B :: w := by
  induction r generalizing x with
  | zero =>
    cases x with
    | nil => simp at hr
    | cons l x =>
      rcases (only_ab hc).1 with rfl | rfl
      · exact (not_ab (v := x ++ y) (w := z) he).elim
      · exact ⟨0, le_rfl, x, rfl⟩
  | succ r ih =>
    cases x with
    | nil => simp at hr
    | cons l x =>
      obtain ⟨hl,hc'⟩ := only_ab hc
      rcases hl with rfl | rfl
      · rw [List.count_cons_self] at hr
        rw [run, List.replicate_succ, List.cons_append, List.cons_append] at he
        obtain ⟨j,hj,w,hw⟩ := ih (Nat.lt_of_succ_lt_succ hr) hc' (List.lex_cons_iff.mp he)
        refine ⟨j+1, Nat.succ_le_succ hj, w, ?_⟩
        rw [run, List.replicate_succ, List.cons_append, hw]
      · exact ⟨0, Nat.zero_le _, x, rfl⟩

private theorem front_tail {r : ℕ} {x y z : Word} (hc : x.count C = 0)
    (he : Earlier (x ++ y) (run A r ++ B :: z)) :
    x.count A - r ≤ pairs B A x ∧
    (r < x.count A → pairs B A x ≤ x.count A - r →
      x = run A r ++ B :: (run A (x.count A - r) ++ run B (x.count B - 1))) := by
  by_cases hr : r < x.count A
  · obtain ⟨j, hj, w, hw⟩ := first_b hr hc he
    have hwa : x.count A = j + w.count A := by
      rw [hw, List.count_append, List.count_cons_of_ne ba, run, List.count_replicate_self]
    have hwb : x.count B = w.count B + 1 := by
      rw [hw, List.count_append, List.count_cons_self, run, List.count_replicate]
      simp [ab]
    have hwc : w.count C = 0 := by
      rw [hw, List.count_append, List.count_cons] at hc
      omega
    have hwp : pairs B A x = pairs B A w + w.count A := by
      rw [hw, pairs_append, pairs_run ba, pairs, run, List.count_replicate]
      simp [ab]
    refine ⟨by omega, ?_⟩
    intro _ hp
    have hjr : j = r := by omega
    have hw0 : pairs B A w = 0 := by omega
    rw [← hjr, show x.count A - j = w.count A by omega,
      show x.count B - 1 = w.count B by omega, ← empty_cost hwc hw0, hw]
  · exact ⟨by omega, fun h => (hr h).elim⟩

private theorem front_bound {q r : ℕ} {x y z : Word} (hpos : 0 < x.count A)
    (hc : x.count C = 0) (he : Earlier (x ++ y) (run B q ++ (run A r ++ B :: z))) :
    q*x.count A + (x.count A - r) ≤ pairs B A x ∧
    (r < x.count A → pairs B A x ≤ q*x.count A + (x.count A - r) →
      x = run B q ++ (run A r ++ B :: (run A (x.count A - r) ++ run B (x.count B - (q+1))))) := by
  induction q generalizing x with
  | zero =>
    simpa only [run, List.replicate_zero, List.nil_append, Nat.zero_mul, Nat.zero_add] using
      (front_tail (r := r) (y := y) (z := z) hc he)
  | succ q ih =>
    cases x with
    | nil => simp at hpos
    | cons l x =>
      obtain ⟨hl,hc'⟩ := only_ab hc
      rw [run, List.replicate_succ, List.cons_append, List.cons_append] at he
      rcases hl with rfl | rfl
      · exact (not_ab he).elim
      · rw [List.count_cons_of_ne ba] at hpos
        obtain ⟨hlow, heq⟩ := ih hpos hc' (List.lex_cons_iff.mp he)
        rw [List.count_cons_of_ne ba, List.count_cons_self, Nat.succ_mul, pairs, ite_eq_left rfl]
        refine ⟨by omega, ?_⟩
        intro hr hp
        have ht := heq hr (by omega)
        rw [show x.count B+1-(q+1+1) = x.count B-(q+1) by omega, run,
          List.replicate_succ, List.cons_append]
        exact congrArg (List.cons B) ht

theorem lex_cost {a b q h i : ℕ} {x y z : Word} (hh : 0 < h) (ha : h < a)
    (hb : 1 ≤ b) (hi : i ≤ a) (hx : x.count A = a-i) (hc : x.count C = 0)
    (he : Earlier (x ++ [C] ++ y) (front a b q h ++ [C] ++ z)) :
    q*(a-i)+(h-i) ≤ pairs B A x := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  by_cases hi' : i = a
  · rw [hi', Nat.sub_self, Nat.mul_zero, Nat.sub_eq_zero_of_le ha.le]
    exact Nat.zero_le _
  simp only [front, List.append_assoc, List.singleton_append] at he
  have hl := (front_bound (by omega) hc he).1
  rw [hx, show a-i-(a-(h+1)) = h+1-i by omega] at hl
  exact hl

theorem lex_equal {a b q h : ℕ} {x y z : Word} (hh : 0 < h) (ha : h < a)
    (hb : 1 ≤ b) (hx : Zone x a (b+q))
    (he : Earlier (x ++ [C] ++ y) (front a b q h ++ [C] ++ z))
    (hp : pairs B A x ≤ q*a+h) : x = front a b q h := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  obtain ⟨hxa,hxb,hxc⟩ := hx
  simp only [front, List.append_assoc, List.singleton_append] at he
  have heq := (front_bound (by omega) hxc he).2
  rw [hxa, hxb, show a-(a-h) = h by omega, show b+1+q-(q+1) = b by omega] at heq
  simpa [front, List.append_assoc] using heq (by omega) hp

end TernaryRows
