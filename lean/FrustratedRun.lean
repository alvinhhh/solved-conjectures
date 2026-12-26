import Std

/-! A reversed word records the last preference first. Both spots and ranks start at zero. -/
namespace Frustrated

abbrev Vacancies := Nat → Prop

def fill (f : Vacancies) (p : Nat) : Vacancies := fun i => f i ∧ i ≠ p

/-- A legal parking step. The second alternative requires the largest vacancy
to be strictly to the right of the occupied preference. -/
def Step (f : Vacancies) (x p : Nat) : Prop :=
  f p ∧ (x = p ∨ (¬ f x ∧ x < p ∧ ∀ i, f i → i ≤ p))

def next (h x p : Nat) : Nat := if x = p then h else p

/-- The final index is the smallest unlucky position so far, or n. -/
inductive Run (n : Nat) : List Nat → Vacancies → Nat → Prop
  | nil : Run n [] (fun i => i < n) n
  | add {xs f h x p} : Run n xs f h → Step f x p →
      Run n (x :: xs) (fill f p) (next h x p)

def successful (n : Nat) (word : List Nat) : Prop :=
  word.length = n ∧ ∃ f h, Run n word.reverse f h

theorem step_unique {f : Vacancies} {x p q : Nat} (a : Step f x p) (b : Step f x q) :
    p = q := by
  rcases a with ⟨hp, h | ⟨h, _, ap⟩⟩ <;> rcases b with ⟨hq, g | ⟨g, _, aq⟩⟩
  · exact h.symm.trans g
  · exact (g (h.symm ▸ hp)).elim
  · exact (h (g.symm ▸ hq)).elim
  · exact Nat.le_antisymm (aq _ hp) (ap _ hq)

theorem run_unique {n : Nat} {xs f h g k} (a : Run n xs f h) (b : Run n xs g k) :
    f = g ∧ h = k := by
  induction a generalizing g k with
  | nil => cases b; exact ⟨rfl,rfl⟩
  | add r a ih =>
    cases b with
    | add s b =>
      obtain ⟨rfl,rfl⟩ := ih s
      have e := step_unique a b
      cases e
      exact ⟨rfl,rfl⟩

theorem run_bounds {n : Nat} {xs f h} (a : Run n xs f h) :
    h ≤ n ∧ ∀ i, f i → i < h := by
  induction a with
  | nil => exact ⟨Nat.le_refl _,fun _ h => h⟩
  | @add xs f h x p r s ih =>
    have hlt := ih.2 p s.1
    unfold next
    split
    · exact ⟨ih.1, fun i hi => ih.2 i hi.1⟩
    · rename_i ne
      refine ⟨Nat.le_trans (Nat.le_of_lt hlt) ih.1, ?_⟩
      intro i hi
      exact Nat.lt_of_le_of_ne ((s.2.resolve_left ne).2.2 i hi.1) hi.2

theorem step_le {f : Vacancies} {x p : Nat} (s : Step f x p) : x ≤ p := by
  rcases s.2 with e | a
  · exact Nat.le_of_eq e
  · exact Nat.le_of_lt a.2.1

theorem last_bound {n x : Nat} {xs f h} (a : Run n (x :: xs) f h) :
    x < h := by
  cases a with
  | @add _ f h _ p r s =>
    unfold next
    split
    · exact Nat.lt_of_le_of_lt (step_le s) ((run_bounds r).2 p s.1)
    · rename_i ne
      exact (s.2.resolve_left ne).2.1

theorem all_in_range {n : Nat} {xs f h} (a : Run n xs f h) :
    ∀ x ∈ xs, x < n := by
  induction a with
  | nil => simp
  | @add xs f h x p a b ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · have hh := run_bounds a
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (step_le b) (hh.2 p b.1)) hh.1
    · exact ih z hz

end Frustrated
