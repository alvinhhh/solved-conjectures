import JointPolicy

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

/-- Units of charge are one hundred and twelfths of an unmatched label.
The first argument is the label assigned by the comparison matching. -/
def bill (p : Mode) (x y : Tag) : ℕ :=
  if finalTurn p x then 0 else
  match x,y with
  | .fresh,.fresh => 56
  | .fresh,.regular => if p = .special then 32 else 28
  | .regular,.fresh => if p = .special then 24 else 28
  | .regular,.regular => 14
  | .light,.fresh | .fresh,.light => if p = .special then 16 else 14
  | _,_ => if p = .special then 8 else 7

theorem bill_covers (p : Mode) (x y : Tag) (hy : finalTurn p y = false) :
    112 * (chance p x y * (weight p x * weight p y)) ≤ bill p x y := by
  cases p <;> cases x <;> cases y <;>
    simp [finalTurn,once] at hy <;> norm_num [finalTurn,once,chance,weight,bill]

structure Bag where
  a : ℕ
  b : ℕ
  c : ℕ

def push (x : Tag) (s : Bag) : Bag :=
  match x with
  | .fresh => ⟨s.a+1,s.b,s.c⟩
  | .regular => ⟨s.a,s.b+1,s.c⟩
  | .light => ⟨s.a,s.b,s.c+1⟩
  | .old => s

def bank (p : Mode) (s : Bag) : ℕ :=
  let u := s.a / 2 + s.b
  match p with
  | .two => 56 * (s.a/2)
  | .evenCase => 56 * (s.a/2) + 14 * (u/2) + 7 * ((s.c + u%2)/2) +
      21 * (s.a%2) + 7 * ((s.a%2 + u%2)/2)
  | .special => 56 * (s.a/2) + 18*(s.a%2) + 14 * (((s.a+1)/2+s.b)/2) + 8*s.c

theorem push_swap (s : Bag) (x y : Tag) : push x (push y s) = push y (push x s) := by
  cases x <;> cases y <;> rfl

theorem push_le (p : Mode) (s : Bag) (x : Tag) : bank p s ≤ bank p (push x s) := by
  cases p <;> cases x <;> simp only [push,bank] <;> omega

theorem shift_le (p : Mode) (s : Bag) (x : Tag) (b : Bool) :
    bank p (push (advance x b) s) ≤ bank p (push x s) := by
  cases x with
  | regular | light | old =>
    cases b <;> exact push_le p s _
  | fresh =>
    cases p <;> cases b <;> simp only [advance,push,bank] <;> omega

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

def Covers (p : Mode) (s : Bag) (x y : Tag) : Prop :=
  bill p x y + bank p (push (advance y (once x)) s) ≤ bank p (push x (push y s))

private theorem cover_two (s : Bag) (x y : Tag) (hy : finalTurn .two y = false) :
    Covers .two s x y := by
  cases x <;> cases y <;>
    simp [Covers,finalTurn,once,bill,advance,push,bank] at hy ⊢ <;> omega

private theorem cover_even (s : Bag) (x y : Tag) (hy : finalTurn .evenCase y = false) :
    Covers .evenCase s x y := by
  cases x <;> cases y <;>
    simp [Covers,finalTurn,once,bill,advance,push,bank] at hy ⊢ <;> try omega
  all_goals
    by_cases he : s.a % 2 = 0 <;> by_cases hu : (s.a/2 + s.b)%2 = 0 <;> omega

private theorem cover_special (s : Bag) (x y : Tag) (hy : finalTurn .special y = false) :
    Covers .special s x y := by
  cases x <;> cases y <;>
    simp [Covers,finalTurn,once,bill,advance,push,bank] at hy ⊢ <;> omega

theorem merge_le (p : Mode) (s : Bag) (x y : Tag) (hy : finalTurn p y = false) :
    bill p x y + bank p (push (advance y (once x)) s) ≤ bank p (push x (push y s)) := by
  cases p with
  | two => exact cover_two s x y hy
  | evenCase => exact cover_even s x y hy
  | special => exact cover_special s x y hy

def startBank (p : Mode) (n : ℕ) := bank p ⟨n,0,0⟩

def useThree (n : ℕ) : Mode := if n % 4 = 1 then .special else .evenCase

theorem useThree_cap (n : ℕ) : cap (useThree n) = 3 := by
  unfold useThree
  split <;> rfl

def remainder (n : ℕ) : ℕ :=
  if n % 4 = 0 then 0 else if n % 4 = 1 then 18 else if n % 4 = 2 then 56 else 84

theorem start_two (n : ℕ) : startBank .two n = 56 * (n / 2) := rfl

theorem start_three (n : ℕ) :
    startBank (useThree n) n = 126 * (n / 4) + remainder n := by
  unfold useThree
  split <;> simp only [startBank,bank,remainder] <;> split_ifs <;> omega

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {V U S : Block} {p : Mode} {h : History} {i j : ℕ}

def bound (p : Mode) (h : History) (i : ℕ) := weight p (mark h i)

theorem prod_nonneg (p : Mode) (h : History) (S : Block) :
    0 ≤ ∏ i ∈ S, bound p h i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact mul_nonneg (weight_nonneg ..) ih

theorem prod_miss (p : Mode) (h : History) (hd : Disjoint S U) :
    (∏ i ∈ S, bound p (U::h) i) = ∏ i ∈ S, bound p h i := by
  apply prod_congr rfl
  intro i hi
  rw [bound,mark_out h (disjoint_left.mp hd hi),bound]

theorem pair_upper (hs : ({i,j} : Block) ⊆ V) (ne : i ≠ j) (hi : i ∈ S)
    (old : vac (policy p V) h (insert j S) ≤ ∏ a ∈ insert j S, bound p h a) :
    vac (policy p V) ({i,j}::h) S ≤ ∏ a ∈ S, bound p ({i,j}::h) a := by
  rw [pair p h hs ne hi]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj]
    exact prod_nonneg ..
  have hd : Disjoint (S.erase i) ({i,j} : Block) := by
    rw [disjoint_insert_right,disjoint_singleton_right]
    simp [hj]
  rw [ite_eq_right hj]
  refine (mul_le_mul_of_nonneg_left old (show 0 ≤ odds p h i j from chance_nonneg ..)).trans ?_
  rw [prod_insert hj,← mul_prod_erase S (bound p h) hi,
    ← mul_prod_erase S (bound p ({i,j}::h)) hi,prod_miss p h hd]
  have hu : odds p h i j * (bound p h i * bound p h j) ≤ bound p ({i,j}::h) i := by
    unfold bound
    rw [mark_pair h ne]
    exact post_bound ..
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (prod_nonneg p h (S.erase i)))
  exact le_of_eq (by ring)

theorem vacancy_product (p : Mode) (hl : Legal 2 V h) (S : Block) :
    vac (policy p V) h S ≤ ∏ a ∈ S, bound p h a := by
  induction h generalizing S with
  | nil => simp [vac_start,bound,mark,weight]
  | cons U h ih =>
    have hp : Legal 2 V h := fun A ha => hl A (List.mem_cons_of_mem U ha)
    obtain ⟨hs,hc⟩ := hl U (List.mem_cons_self ..)
    by_cases hd : Disjoint S U
    · rw [vac_miss _ _ hd,prod_miss _ _ hd]
      exact ih hp S
    rcases cases_row hc with rfl | ⟨a,rfl⟩ | ⟨a,b,ne,rfl⟩
    · simp at hd
    · rw [alone p h (singleton_subset_iff.mp hs) (by simpa using hd : a ∈ S)]
      exact prod_nonneg ..
    by_cases ha : a ∈ S
    · exact pair_upper hs ne ha (ih hp _)
    have hb : b ∈ S := by simpa [disjoint_insert_right,ha] using hd
    rw [pair_comm]
    rw [pair_comm] at hs
    exact pair_upper hs ne.symm hb (ih hp _)

theorem chance_cost (hl : Legal 2 V h) (hs : ({i,j} : Block) ⊆ V)
    (ne : i ≠ j) (hw : visits h j + 1 < cap p) :
    112 * openProb p V ({i,j}::h) i ≤ bill p (mark h i) (mark h j) := by
  have hp := vacancy_product p hl {i,j}
  rw [prod_pair ne] at hp
  rw [left_free p h hs ne]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
    (show 0 ≤ odds p h i j from chance_nonneg ..)) (by norm_num : (0:ℝ) ≤ 112)).trans
      (bill_covers _ _ _ (can_wait h j hw))

end
end DegreeGap.Joint
