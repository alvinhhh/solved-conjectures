import AnimalMinors

/-! Index the two candidate sources by 0 and 1, with paired rows to distance k and a nonempty tail. -/

namespace DirectedAnimals.Quota

open Finset
open scoped Classical

def middle : ℕ → Finset ℤ
  | 0 => {0,1}
  | k+1 => insert (-(k:ℤ)-1) (insert ((k:ℤ)+2) (middle k))

def frame (k : ℕ) : ℕ → Finset ℤ
  | 0 => insert ((k:ℤ)+2) (middle k)
  | r+1 => insert ((k:ℤ)+3+(r:ℤ)) (frame k r)

def row (P : Pops) (i : ℕ) : Duo := (P (-(i:ℤ)),P ((i:ℤ)+1))
def after (P : Pops) (k j : ℕ) := P ((k:ℤ)+2+(j:ℤ))

def across (d : ℕ) (P : Pops) (i : ℕ) := pair d (row P i) (row P (i+1))
def beyond (d : ℕ) (P : Pops) (k r : ℕ) : ℤ :=
  ∏ j ∈ range r, (ways d (after P k j) (after P k (j+1)) : ℤ)
def terminal (d : ℕ) (P : Pops) (k r : ℕ) : ℤ :=
  (ways d (row P k).2 (after P k 0) : ℤ) * beyond d P k r

variable {k r i d n : ℕ} {P : Pops} {y z : ℤ}

@[simp] theorem mem_middle : y ∈ middle k ↔ -(k:ℤ) ≤ y ∧ y ≤ (k:ℤ)+1 := by
  induction k with
  | zero => simp [middle]; omega
  | succ k ih => simp only [middle,mem_insert,ih]; omega

@[simp] theorem mem_frame : y ∈ frame k r ↔ -(k:ℤ) ≤ y ∧ y ≤ (k:ℤ)+2+r := by
  induction r with
  | zero => simp [frame]; omega
  | succ r ih => simp only [frame,mem_insert,ih]; omega

theorem row_pos (h : occupied P (frame k r)) (b : i ≤ k) : positive (row P i) := by
  constructor
  · exact (h (-(i:ℤ))).mp (by rw [mem_frame]; omega)
  · exact (h ((i:ℤ)+1)).mp (by rw [mem_frame]; omega)

theorem after_pos (h : occupied P (frame k r)) (b : i ≤ r) : 0 < after P k i :=
  (h _).mp (by rw [mem_frame]; omega)

theorem pop_middle (P : Pops) (k : ℕ) :
    ∑ y ∈ middle k, P y = ∑ j ∈ range (k+1), ((row P j).1+(row P j).2) := by
  induction k with
  | zero => simp [middle,row]
  | succ k ih =>
    rw [middle,sum_insert (by simp; omega),sum_insert (by simp),ih,sum_range_succ _ (k+1)]
    simp only [row,Nat.cast_add,Nat.cast_one,neg_add_rev]
    rw [show -(1:ℤ)+ -(k:ℤ) = -(k:ℤ)-1 by omega,
        show (k:ℤ)+1+1 = (k:ℤ)+2 by omega]
    omega

theorem pop_frame (P : Pops) (k r : ℕ) :
    ∑ y ∈ frame k r, P y =
    (∑ j ∈ range (k+1), ((row P j).1+(row P j).2)) + ∑ j ∈ range (r+1), after P k j := by
  induction r with
  | zero =>
    rw [frame,sum_insert (by simp),pop_middle]
    simp [after,add_comm]
  | succ r ih =>
    rw [frame,sum_insert (by rw [mem_frame]; omega),ih,sum_range_succ (after P k) (r+1)]
    have e : after P k (r+1) = P (k+3+r) := by unfold after; congr 1; omega
    rw [e]
    omega

def weight (d : ℕ) (P : Pops) (z y : ℤ) : ℤ := term d P z y

theorem outer_step (d : ℕ) (P : Pops) (z : ℤ) (hz : z = 0 ∨ z = 1) (k : ℕ) :
    weight d P z (-k-1) * weight d P z (k+2) = across d P k := by
  have a : toward z (-k-1) = -(k:ℤ) := by unfold toward; split <;> omega
  have b : toward z (k+2) = (k:ℤ)+1 := by unfold toward; split <;> omega
  simp only [weight,term,a,b,across,row,pair,Nat.cast_add,Nat.cast_one,
    show -((k:ℤ)+1) = -k-1 by omega,show (k:ℤ)+1+1=k+2 by omega]

theorem prod_middle (d : ℕ) (P : Pops) (hz : z = 0 ∨ z = 1) (k : ℕ) :
    (∏ y ∈ (middle k).erase z, weight d P z y) =
    weight d P z (1-z) * ∏ i ∈ range k, across d P i := by
  induction k with
  | zero =>
    rcases hz with rfl|rfl
    · simp [middle]
    · simp [middle,show ({0,1} : Finset ℤ).erase 1 = {0} by decide]
  | succ k ih =>
    rw [middle,erase_insert_of_ne (by omega),erase_insert_of_ne (by omega),
      prod_insert (by simp; omega),prod_insert (by simp),ih,prod_range_succ,
      ← outer_step d P z hz k]
    ring

theorem prod_frame (d : ℕ) (P : Pops) (hz : z = 0 ∨ z = 1) (k r : ℕ) :
    (∏ y ∈ (frame k r).erase z, weight d P z y) =
    weight d P z (1-z) * (∏ i ∈ range k, across d P i) * terminal d P k r := by
  induction r with
  | zero =>
    rw [frame,erase_insert_of_ne (by omega),prod_insert (by simp),prod_middle d P hz]
    have e : weight d P z (k+2) = terminal d P k 0 := by
      have b : toward z (k+2) = (k:ℤ)+1 := by unfold toward; split <;> omega
      simp [weight,term,b,terminal,beyond,after,row]
    rw [e,mul_comm]
  | succ r ih =>
    rw [frame,erase_insert_of_ne (by omega),prod_insert (by simp),ih]
    have e : weight d P z (k+3+r) =
        (ways d (after P k r) (after P k (r+1)) : ℤ) := by
      have b : toward z (k+3+r) = (k:ℤ)+2+r := by unfold toward; split <;> omega
      have h : (k:ℤ)+3+r = (k:ℤ)+2+((r+1:ℕ):ℤ) := by omega
      unfold weight term after
      rw [b,h]
    simp only [e,terminal,beyond,prod_range_succ]
    ring

theorem paired_root (hd : 0 < d) (h : occupied P (frame k r)) (hz : z = 0 ∨ z = 1) :
    (rooted d P z : ℤ) =
    weight d P z (1-z) * (∏ i ∈ range k, across d P i) * terminal d P k r := by
  rw [← prod_frame d P hz,root_product h hd (show z ∈ frame k r by rw [mem_frame]; omega),
    Nat.cast_prod]
  rfl

theorem paired_gain (hd : 0 < d) (h : occupied P (frame k r)) :
    (rooted d P 1 : ℤ) - rooted d P 0 =
    start d (row P 0) * (∏ i ∈ range k, across d P i) * terminal d P k r := by
  rw [paired_root hd h (Or.inr rfl),paired_root hd h (Or.inl rfl),← sub_mul,← sub_mul]
  have h₁ : toward 1 0 = 1 := by decide
  have h₂ : toward 0 1 = 0 := by decide
  simp [weight,term,start,row,h₁,h₂]

end DirectedAnimals.Quota
