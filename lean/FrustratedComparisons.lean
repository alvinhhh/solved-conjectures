import FrustratedCode

/-! Adjacent preferences and their corresponding transitions. -/
namespace Frustrated

inductive Event
  | rise
  | drop
  | flat
  deriving DecidableEq, BEq, Repr

def actual (x y : Nat) :=
  if x < y then Event.rise else if x = y then Event.flat else Event.drop

def change (a b : Mark) :=
  if a.2 < b.2 then Event.rise
  else if a.2 = b.2 ∧ b.1 ≤ a.1 then Event.flat else Event.drop

def adjacent {α : Type} (g : α → α → Event) : List α → List Event
  | b :: a :: c => g a b :: adjacent g (a :: c)
  | _ => []

theorem actual_skip (i j t : Nat) : actual (skip t i) (skip t j) = actual i j := by
  simp only [actual,skip_lt,skip_eq]

theorem adjacent_skip (xs : List Nat) (t : Nat) :
    adjacent actual (xs.map (skip t)) = adjacent actual xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change actual (skip t y) (skip t x) :: adjacent actual ((y :: ys).map (skip t)) =
        actual y x :: adjacent actual (y :: ys)
      rw [ih, actual_skip]

theorem change_correct {h t r} (u : allowed h t r) (x : Nat) :
    actual (skip (slot h t r) x) r = change (h,x) (t,r) := by
  have e1 : skip (slot h t r) x < r ↔ x < r := by
    unfold slot skip
    unfold allowed at u
    split <;> split <;> omega
  have e2 : skip (slot h t r) x = r ↔ x = r ∧ t ≤ h := by
    unfold slot skip
    unfold allowed at u
    split <;> split <;> omega
  simp only [actual,change,e1,e2]

theorem build_adjacent {c : Code} (v : valid c) :
    adjacent actual (build c) = adjacent change c := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    rw [valid] at v
    cases c with
    | nil => rfl
    | cons a c =>
      specialize ih v.1
      let s := slot a.1 b.1 b.2
      change actual (skip s a.2) b.2 :: adjacent actual ((build (a :: c)).map (skip s)) =
        change a b :: adjacent change (a :: c)
      rw [adjacent_skip, ih]
      exact congrArg (fun e => e :: adjacent change (a :: c)) (change_correct v.2 a.2)

/-- Compare successive preferences, starting with the last pair. -/
def comparisons (word : List Nat) := adjacent actual word.reverse

theorem preferences_comparisons {c} (v : valid c) :
    comparisons (preferences c) = adjacent change c := by
  rw [comparisons,preferences,List.reverse_reverse,build_adjacent v]

end Frustrated
