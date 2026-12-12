import LastLengths
import LastSpread

/-! The kth row records the values attainable with support size k. -/
namespace LastGap

private theorem row_cons (b : Nat) (xs : List Nat) (k : Nat) :
    row (b::xs) (k+1) = row xs k := by
  simp [row]

private theorem grow_zero (W s a prev : Nat) (xs : List Nat) :
    row (grow W s a prev xs) 0 = row xs 0 ||| takePos W s a prev := by
  cases xs <;> simp [grow, row]

private theorem grow_succ (W s a prev : Nat) (xs : List Nat) (k : Nat) :
    row (grow W s a prev xs) (k+1) =
      row xs (k+1) ||| takePos W s a (row xs k) := by
  induction xs generalizing prev k with
  | nil => simp [grow, row, takePos_zero]
  | cons b xs ih =>
    rw [grow, row_cons, row_cons]
    cases k with
    | zero =>
      rw [grow_zero, show row (b::xs) 0 = b by simp [row]]
    | succ k =>
      rw [row_cons]
      exact ih b k

theorem rows_bit {W s x : Nat} {w : List Nat} (hf : Fits W s w) (hx : x < W) (k : Nat) :
    (row (rows W s w) k).testBit x = true ↔ Has w x k := by
  induction w generalizing x k with
  | nil =>
    rw [rows, has_nil]
    cases k with
    | zero => simp [row, Nat.testBit_one_eq_true_iff_self_eq_zero]
    | succ k => simp [row]
  | cons a w ih =>
    have ha := hf a (List.mem_cons_self ..)
    have ht : Fits W s w := fun b hb => hf b (List.mem_cons_of_mem a hb)
    rw [rows, has_cons]
    cases k with
    | zero =>
      rw [grow_zero, takePos_zero, Nat.or_zero, ih ht hx 0]
      simp
    | succ k =>
      rw [grow_succ, Nat.testBit_or, Bool.or_eq_true, takePos_bit hx ha, ih ht hx (k+1)]
      constructor
      · rintro (h | ⟨y, t, hy, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨y, t, k, (ih ht (show y < W by omega) k).mp hy, he, rfl⟩
      · rintro (h | ⟨y, t, j, hy, he, hj⟩)
        · exact Or.inl h
        · have : j = k := by omega
          subst j
          exact Or.inr ⟨y, t, (ih ht (show y < W by omega) k).mpr hy, he⟩

end LastGap
