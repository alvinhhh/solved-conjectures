import Init

namespace PopOrbit

def iter {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => f (iter f x n)

def listsOrbit {α : Type} (f : α → α) (x : α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ y, y ∈ l ↔ ∃ n, iter f x n = y

def maximum {α : Type} (f : α → α) (m : Nat) : Prop :=
  (∀ x, ∃ l, listsOrbit f x l ∧ l.length ≤ m) ∧
  (∃ x l, listsOrbit f x l ∧ l.length = m)

theorem of_table {α : Type} (f : α → α) (t : α → List α) (m : Nat) (w : α)
    (chk : ∀ x, (t x).Nodup ∧ (t x).length ≤ m ∧
      (∀ y, y ∈ t x ↔ ∃ i : Fin m, iter f x i.val = y) ∧
      iter f x m = iter f x (m - 1))
    (hw : (t w).length = m) (hm : 0 < m) : maximum f m := by
  have exactOrbit (x : α) : listsOrbit f x (t x) := by
    obtain ⟨nd, _, mem, stable⟩ := chk x
    refine ⟨nd, ?_⟩
    intro y
    rw [mem y]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h
      exact ⟨i.val, hi⟩
    · intro h
      obtain ⟨n, rfl⟩ := h
      induction n with
      | zero => exact ⟨⟨0, hm⟩, rfl⟩
      | succ n ih =>
        obtain ⟨i, hi⟩ := ih
        rw [iter, ← hi]
        by_cases hnext : i.val + 1 < m
        · exact ⟨⟨i.val + 1, hnext⟩, rfl⟩
        · have last : i.val + 1 = m :=
            Nat.le_antisymm i.isLt (Nat.le_of_not_gt hnext)
          refine ⟨i, ?_⟩
          rw [← last] at stable
          exact stable.symm
  exact ⟨fun x => ⟨t x, exactOrbit x, (chk x).2.1⟩, ⟨w, t w, exactOrbit w, hw⟩⟩

end PopOrbit
