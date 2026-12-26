import FrustratedWords
import FrustratedComparisons

/-! A recurrence using the current height and rank and the three accumulated counts. -/
namespace Frustrated

abbrev Tally := Nat × Nat × Nat
abbrev State := Mark × Tally

def counts (l : List Event) : Tally :=
  (l.count .rise, l.count .drop, l.count .flat)

def statistics (word : List Nat) := counts (comparisons word)

def increment (e : Event) (m : Tally) : Tally :=
  (m.1 + if e == .rise then 1 else 0,
   m.2.1 + if e == .drop then 1 else 0,
   m.2.2 + if e == .flat then 1 else 0)

theorem counts_cons (e : Event) (es : List Event) :
    counts (e :: es) = increment e (counts es) := by
  simp only [counts,increment,List.count_cons]

def headMark : Code → Mark
  | [] => (0,0)
  | a :: _ => a

def summary (c : Code) : State := (headMark c,counts (adjacent change c))

def start : State := ((0,0),(0,0,0))

def advance (s : State) (b : Mark) : State :=
  (b, if s.1.1 = 0 then s.2 else increment (change s.1 b) s.2)

theorem summary_height (c : Code) : (summary c).1.1 = ht c := by
  cases c <;> rfl

theorem summary_step {c} (v : valid c) (b : Mark) :
    summary (b :: c) = advance (summary c) b := by
  cases c with
  | nil => rfl
  | cons a c =>
    rw [valid] at v
    have ne : a.1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt v.2.2)
    have hn : (summary (a :: c)).1.1 ≠ 0 := ne
    rw [advance,ite_eq_right hn]
    exact congrArg (fun t => (b,t)) (counts_cons (change a b) (adjacent change (a :: c)))

def stepWeight (w : State → Nat) (s : State) :=
  ((options s.1.1).map fun b => w (advance s b)).sum

/-- Successive pullbacks of a terminal weight, evaluated at the empty state. -/
def transfer : Nat → (State → Nat) → Nat
  | 0, w => w start
  | n+1, w => transfer n (stepWeight w)

theorem sum_rows {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.map_append,List.sum_append_nat,ih,List.map_cons,List.sum_cons]

theorem transfer_eq (n : Nat) (w : State → Nat) :
    transfer n w = ((codes n).map fun c => w (summary c)).sum := by
  induction n generalizing w with
  | zero => simp [transfer,codes,summary,headMark,counts,start,adjacent]
  | succ n ih =>
    rw [transfer, ih, codes, sum_rows]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    simp only [stepWeight,summary_height,List.map_map,Function.comp_def,summary_step (mem_codes.mp hc).1]

def distribution (n : Nat) (t : Tally) :=
  transfer n (fun s => if s.2 == t then 1 else 0)

theorem indicator_count {α : Type} (l : List α) (f : α → Tally) (t : Tally) :
    (l.map fun c => if f c == t then 1 else 0).sum = (l.map f).count t := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.count_cons,List.sum_cons,ih,Nat.add_comm]

theorem distribution_words (n : Nat) (t : Tally) :
    distribution n t = ((words n).map statistics).count t := by
  rw [distribution,transfer_eq,words,List.map_map,← indicator_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  change (if (counts (adjacent change c) == t) then 1 else 0 : Nat) =
    (if (counts (comparisons (preferences c)) == t) then 1 else 0 : Nat)
  rw [preferences_comparisons (mem_codes.mp hc).1]

/-- For any complete listing without repetitions of the successful words,
the recurrence gives every coefficient of the joint distribution. -/
theorem question_4_2 {n : Nat} {l : List (List Nat)}
    (distinct : l.Nodup) (complete : ∀ a, a ∈ l ↔ successful n a) (a d p : Nat) :
    distribution n (a,d,p) = (l.map statistics).count (a,d,p) := by
  have e : List.Perm (words n) l := by
    apply (List.perm_ext_iff_of_nodup (words_nodup n) distinct).mpr
    intro x
    rw [mem_words,complete]
  rw [distribution_words]
  exact List.perm_iff_count.mp (e.map statistics) _

end Frustrated
