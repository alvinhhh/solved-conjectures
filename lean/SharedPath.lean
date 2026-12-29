import SharedModel

set_option autoImplicit false
set_option warningAsError true

namespace OrderCover

variable {α : Type} [DecidableEq α]

theorem path_front {a x : α} {t s w : List α}
    (h : a :: t ∈ List.scanl move (x :: s) w) : a ∈ x :: w := by
  induction w generalizing x s with
  | nil =>
    simp only [List.scanl_nil, List.mem_singleton] at h
    exact List.mem_cons.mpr (.inl (List.cons.inj h).1)
  | cons y ys ih =>
    rw [List.scanl_cons, List.mem_cons] at h
    rcases h with eq | later
    · exact List.mem_cons.mpr (.inl (List.cons.inj eq).1)
    · exact List.mem_cons.mpr (.inr (ih (x := y) later))

theorem path_nodup {x : α} {s w : List α} (nw : (x :: w).Nodup) :
    (List.scanl move (x :: s) w).Nodup := by
  induction w generalizing x s with
  | nil => simp
  | cons y ys ih =>
    rw [List.scanl_cons, List.nodup_cons]
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nw
    exact ⟨fun h => fresh (path_front (x := y) h), ih rest⟩

/-- After two distinct moves, the two front entries record those moves in reverse. -/
theorem path_return {a b x : α} {tail s w : List α} (nw : (x :: w).Nodup)
    (h : a :: b :: tail ∈ List.scanl move (x :: s) w) :
    (x = a ∧ s = b :: tail) ∨ ∃ u z, x :: w = u ++ (b :: a :: z) := by
  induction w generalizing x s with
  | nil =>
    simp only [List.scanl_nil, List.mem_singleton] at h
    exact .inl (List.cons.inj h.symm)
  | cons y ys ih =>
    rw [List.scanl_cons, List.mem_cons] at h
    rcases h with eq | later
    · exact .inl (List.cons.inj eq.symm)
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nw
    have ne : x ≠ y := fun eq => fresh (List.mem_cons.mpr (.inl eq))
    rw [move, List.erase_cons_tail (by simpa using ne)] at later
    rcases ih (s := x :: s.erase y) rest later with ⟨e, es⟩ | ⟨u, z, e⟩
    · subst y
      have hb : x = b := (List.cons.inj es).1
      exact .inr ⟨[], ys, by rw [hb]; rfl⟩
    · exact .inr ⟨x :: u, z, congrArg (List.cons x) e⟩

theorem simple_pair {a b : α} {tail w : List α} (nw : w.Nodup)
    (first : ∀ u, w ≠ a :: u) (pair : ∀ u z, w ≠ u ++ (b :: a :: z)) :
    (List.scanl move (a :: b :: tail) w).Nodup := by
  cases w with
  | nil => simp
  | cons x xs =>
    rw [List.scanl_cons, List.nodup_cons]
    refine ⟨fun h => ?_, path_nodup nw⟩
    rcases path_return nw h with ⟨e, _⟩ | ⟨u, z, e⟩
    · exact first xs (congrArg (fun y => y :: xs) e)
    · exact pair u z e

/-- If only the last move can be a, check the move just before it. -/
theorem path_simple_last {a b x : α} {tail p : List α} (nw : (p ++ [x]).Nodup)
    (fresh : a ∉ p) (last : x = a → p ≠ [] ∧ p.getLast? ≠ some b) :
    (List.scanl move (a :: b :: tail) (p ++ [x])).Nodup := by
  apply simple_pair nw
  · intro u e
    cases p with
    | nil => exact (last (List.cons.inj e).1).1 rfl
    | cons y ys => exact fresh (List.mem_cons.mpr (.inl (List.cons.inj e).1.symm))
  · intro u z e
    cases z with
    | nil =>
      have split : p ++ [x] = (u ++ [b]) ++ [a] := by rw [List.append_assoc]; exact e
      obtain ⟨ep, ex⟩ := List.append_inj' split rfl
      exact (last (List.cons.inj ex).1).2 (by simp [ep])
    | cons y ys =>
      have ep := congrArg List.dropLast e
      simp only [List.dropLast_append_cons, List.dropLast_cons_cons,
        List.dropLast_singleton, List.append_nil] at ep
      exact fresh (by rw [ep]; simp)

end OrderCover
