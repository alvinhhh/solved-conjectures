import ParikhAppend

namespace ParikhDistance

open Letter

theorem pair_le (x y : Letter) (w : Word) :
    occ [x,y] w ≤ occ [x] w * occ [y] w := by
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [occ_cons, occ_nil]
    by_cases hx : q = x
    · simp only [hx, ↓reduceIte]
      calc
        occ [x,y] w + occ [y] w ≤
            occ [x] w * occ [y] w + occ [y] w :=
          Nat.add_le_add_right ih _
        _ = (occ [x] w + 1) * occ [y] w := by ring
        _ ≤ (occ [x] w + 1) * (occ [y] w + if x = y then 1 else 0) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · simp only [hx, ↓reduceIte, Nat.add_zero]
      exact le_trans ih (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem pair_full (w : Word) (ha : occ [a] w = 0) (hd : occ [d] w = 0)
    (h : occ [b,c] w = occ [b] w * occ [c] w) :
    w = run b (occ [b] w) ++ run c (occ [c] w) := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    cases q with
    | a => simp [occ_cons] at ha
    | d => simp [occ_cons] at hd
    | b =>
      simp [occ_cons] at ha hd h ⊢
      have ht : occ [b,c] w = occ [b] w * occ [c] w :=
        Nat.add_right_cancel (h.trans (by ring))
      simp only [run]
      rw [List.replicate_succ, List.cons_append]
      exact congrArg (List.cons b) (ih ha hd ht)
    | c =>
      simp [occ_cons] at ha hd h ⊢
      have hb : occ [b] w = 0 := by
        have hh : occ [b] w * occ [c] w + occ [b] w ≤
            occ [b] w * occ [c] w + 0 := by
          calc
            _ = occ [b,c] w := by rw [h]; ring
            _ ≤ _ := pair_le b c w
        exact Nat.eq_zero_of_le_zero (Nat.add_le_add_iff_left.mp hh)
      have ht : occ [b,c] w = occ [b] w * occ [c] w := by
        simpa only [hb, Nat.zero_mul] using h
      have hw := ih ha hd ht
      simp only [hb, run, List.replicate_zero, List.nil_append] at hw ⊢
      rw [List.replicate_succ]
      exact congrArg (List.cons c) hw

theorem pair_empty (w : Word) (ha : occ [a] w = 0) (hd : occ [d] w = 0)
    (h : occ [b,c] w = 0) :
    w = run c (occ [c] w) ++ run b (occ [b] w) := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    cases q with
    | a => simp [occ_cons] at ha
    | d => simp [occ_cons] at hd
    | b =>
      simp [occ_cons] at ha hd h ⊢
      obtain ⟨ht, hc⟩ := h
      have hw := ih ha hd ht
      simp only [hc, run, List.replicate_zero, List.nil_append] at hw ⊢
      rw [List.replicate_succ]
      exact congrArg (List.cons b) hw
    | c =>
      simp [occ_cons] at ha hd h ⊢
      simp only [run]
      rw [List.replicate_succ, List.cons_append]
      exact congrArg (List.cons c) (ih ha hd h)

end ParikhDistance
