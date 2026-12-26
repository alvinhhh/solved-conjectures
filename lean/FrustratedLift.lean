import FrustratedRun

/-! Inserting one extra spot that stays vacant throughout a run. -/
namespace Frustrated

def skip (t i : Nat) := if i < t then i else i+1

def close (t i : Nat) := if i < t then i else i-1

theorem skip_ne (t i : Nat) : skip t i ≠ t := by
  unfold skip
  split <;> omega

theorem close_skip (t i : Nat) : close t (skip t i) = i := by
  unfold skip close
  split <;> first | omega | (split <;> omega)

theorem skip_close {t i : Nat} (ne : i ≠ t) : skip t (close t i) = i := by
  unfold skip close
  split <;> first | omega | (split <;> omega)

theorem skip_le (i j t : Nat) : skip t i ≤ skip t j ↔ i ≤ j := by
  unfold skip
  split <;> first | omega | (split <;> omega)

theorem skip_lt (i j t : Nat) : skip t i < skip t j ↔ i < j := by
  unfold skip
  split <;> first | omega | (split <;> omega)

theorem skip_eq (i j t : Nat) : skip t i = skip t j ↔ i = j :=
  ⟨fun e => by simpa only [close_skip] using congrArg (close t) e, congrArg (skip t)⟩

theorem skip_order (i t : Nat) : skip t i < t ↔ i < t := by
  unfold skip
  split <;> omega

def insertVacancy (t : Nat) (f : Vacancies) : Vacancies :=
  fun i => i = t ∨ f (close t i)

theorem vacant_at (t : Nat) (f : Vacancies) : insertVacancy t f t := Or.inl rfl

theorem vacant_skip (t i : Nat) (f : Vacancies) : insertVacancy t f (skip t i) ↔ f i := by
  simp only [insertVacancy, skip_ne, close_skip, false_or]

theorem vacant_fill (t i : Nat) (f : Vacancies) :
    insertVacancy t (fill f i) = fill (insertVacancy t f) (skip t i) := by
  funext j
  apply propext
  by_cases h : j = t
  · subst j
    exact ⟨fun _ => ⟨vacant_at _ _, (skip_ne _ _).symm⟩, fun _ => vacant_at _ _⟩
  · generalize he : close t j = a
    have hj := skip_close h
    rw [he] at hj
    rw [← hj, vacant_skip]
    simp only [fill, vacant_skip, Ne, skip_eq]

theorem lift_step {t h x p : Nat} {f : Vacancies} (s : Step f x p)
    (ht : t ≤ next h x p) :
    Step (insertVacancy t f) (skip t x) (skip t p) ∧
    next (h+1) (skip t x) (skip t p) = next h x p + 1 := by
  have hp := (vacant_skip t p f).2 s.1
  rcases s.2 with e | ⟨a,b,c⟩
  · subst p
    exact ⟨⟨hp,Or.inl rfl⟩,by simp [next]⟩
  · have ne := Nat.ne_of_lt b
    have ne' := mt (skip_eq x p t).mp ne
    simp only [next, ite_eq_right ne, ite_eq_right ne'] at ht ⊢
    have sp : skip t p = p+1 := ite_eq_right (Nat.not_lt.mpr ht)
    refine ⟨⟨hp,Or.inr ⟨mt (vacant_skip t x f).mp a,(skip_lt _ _ _).2 b,?_⟩⟩,sp⟩
    intro i hi
    by_cases dit : i = t
    · omega
    · have hj := skip_close dit
      rw [← hj] at hi ⊢
      exact (skip_le _ _ _).2 (c _ ((vacant_skip _ _ _).mp hi))

theorem lift_run {n : Nat} {xs f h} (r : Run n xs f h) {t : Nat} (ht : t ≤ h) :
    Run (n+1) (xs.map (skip t)) (insertVacancy t f) (h+1) := by
  induction r with
  | nil =>
    have hv : insertVacancy t (fun i => i < n) = fun i => i < n+1 := by
      funext i
      apply propext
      simp only [insertVacancy, close]
      split <;> omega
    rw [hv]
    exact Run.nil
  | @add xs f h x p r s ih =>
    have hp := (run_bounds r).2 p s.1
    have he : t ≤ h := by unfold next at ht; split at ht <;> omega
    have k := lift_step s ht
    rw [List.map_cons, vacant_fill, ← k.2]
    exact Run.add (ih he) k.1

end Frustrated
