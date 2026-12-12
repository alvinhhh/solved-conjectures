import StreamMarkers

/-! Fixed cuts and a separate aligned cell for every block. -/
noncomputable section
namespace BinomialRows.Stream

variable {α : Type*} [LinearOrder α] {z : α}
  {n d C r b : ℕ} {R : Other z → ℕ → ℕ} {w : List α}

def cut (n r B b : ℕ) : ℕ := if b < r then b * B else n

def takeTo (n r B b : ℕ) (w : List α) := w.take (cut n r B b)
def piece (n r B b : ℕ) (w : List α) :=
  (w.drop (cut n r B b)).take (cut n r B (b+1) - cut n r B b)

variable {B : ℕ}
theorem cut_length (h : r*B ≤ n) (b : ℕ) : cut n r B b ≤ n := by
  unfold cut
  split
  · exact (Nat.mul_le_mul_right _ (by omega : b ≤ r)).trans h
  · exact le_rfl

theorem cut_step (h : r*B ≤ n) (hb : b < r) :
    cut n r B b + B ≤ cut n r B (b+1) := by
  rw [cut,ite_eq_left hb,← Nat.succ_mul,cut]
  split
  · exact le_rfl
  · exact (Nat.mul_le_mul_right _ hb).trans h

theorem cut_mono (h : r*B ≤ n) : Monotone (cut n r B) := by
  intro i j hij
  by_cases hj : j < r
  · rw [cut,ite_eq_left (lt_of_le_of_lt hij hj),cut,ite_eq_left hj]
    exact Nat.mul_le_mul_right _ hij
  · exact (cut_length h i).trans (by rw [cut,ite_eq_right hj])

omit [LinearOrder α] in
theorem cut_append (h : r*B ≤ n) (hb : b < r) (w : List α) :
    takeTo n r B (b+1) w = takeTo n r B b w ++ piece n r B b w := by
  unfold takeTo piece
  rw [← List.take_add,Nat.add_sub_of_le (show cut n r B b ≤ cut n r B (b+1) by have := cut_step h hb; omega)]

theorem count_mono (z : α) (w : List α) {i j : ℕ} (h : i ≤ j) :
    (w.take i).count z ≤ (w.take j).count z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add,List.count_append]
  omega

omit [LinearOrder α] in
theorem cut_size (h : r*B ≤ n) (hw : n ≤ w.length) (b : ℕ) :
    (takeTo n r B b w).length = cut n r B b := by
  rw [takeTo,List.length_take,min_eq_left ((cut_length h b).trans hw)]

def slot (z : α) (C : ℕ) (u : List α) := u.count z / C + 1

def Contains (z : α) (a C : ℕ) (u l : List α) : Prop :=
  u.count z ≤ a ∧ a+C ≤ (u ++ l).count z

theorem aligned (z : α) (u l : List α) (hc : 0 < C) (h : 2*C ≤ l.count z) :
    Contains z (slot z C u * C) C u l := by
  have e := Nat.mod_add_div (u.count z) C
  have f := Nat.mod_lt (u.count z) hc
  unfold Contains slot
  rw [Nat.succ_mul,Nat.mul_comm _ C,List.count_append]
  omega

variable [Fintype α]

theorem StreamWord.cell (hw : StreamWord z n d R w)
    (h : r*B ≤ n) (hb : b < r) (hc : 0 < C)
    (hs : 2*C*(1+3*Fintype.card (Other z)) ≤ B) :
    Contains z (slot z C (takeTo n r B b w) * C) C
      (takeTo n r B b w) (piece n r B b w) := by
  apply aligned _ _ _ hc
  have e : w = (takeTo n r B b w ++ piece n r B b w) ++ w.drop (cut n r B (b+1)) := by
    rw [← cut_append h hb,takeTo,List.take_append_drop]
  apply hw.markers e
  · rw [← cut_append h hb,cut_size h hw.long.le]
    exact cut_length h _
  · have he := congrArg List.length (cut_append h hb w)
    rw [List.length_append,cut_size h hw.long.le,cut_size h hw.long.le] at he
    have := cut_step h hb
    omega

end BinomialRows.Stream

#print axioms BinomialRows.Stream.cut
#print axioms BinomialRows.Stream.takeTo
#print axioms BinomialRows.Stream.piece
#print axioms BinomialRows.Stream.cut_length
#print axioms BinomialRows.Stream.cut_step
#print axioms BinomialRows.Stream.cut_mono
#print axioms BinomialRows.Stream.cut_append
#print axioms BinomialRows.Stream.count_mono
#print axioms BinomialRows.Stream.cut_size
#print axioms BinomialRows.Stream.slot
#print axioms BinomialRows.Stream.Contains
#print axioms BinomialRows.Stream.aligned
#print axioms BinomialRows.Stream.StreamWord.cell
