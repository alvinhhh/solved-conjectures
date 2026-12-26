import FrustratedLift

/-! Removing a vacancy and restoring the previous successful word. -/
namespace Frustrated

def eraseVacancy (t : Nat) (f : Vacancies) : Vacancies := fun j => f (skip t j)

theorem erase_fill (t p : Nat) (f : Vacancies) :
    eraseVacancy t (fill f (skip t p)) = fill (eraseVacancy t f) p := by
  funext i
  simp only [fill, eraseVacancy, Ne, skip_eq]

theorem erase_initial {t n : Nat} (le : t ≤ n) :
    eraseVacancy t (fun i => i < n+1) = (fun i => i < n) := by
  funext i
  apply propext
  simp only [eraseVacancy, skip]
  split <;> omega

theorem step_preimage {t x p : Nat} {f : Vacancies} (s : Step f x p)
    (ft : fill f p t) : ∃ y z, x = skip t y ∧ p = skip t z := by
  have hp := ft.2.symm
  have hx : x ≠ t := by
    rcases s.2 with he | ne
    · exact he ▸ hp
    · intro e
      exact ne.1 (e.symm ▸ ft.1)
  exact ⟨close t x,close t p,(skip_close hx).symm,(skip_close hp).symm⟩

theorem lower_step {t h x p : Nat} {f : Vacancies} (s : Step f (skip t x) (skip t p))
    (ht : t ≤ h) (ft : f t) :
    Step (eraseVacancy t f) x p ∧ t ≤ next h x p ∧
      next (h+1) (skip t x) (skip t p) = next h x p + 1 := by
  rcases s.2 with e | ⟨hx,lt,hp⟩
  · have e' := (skip_eq _ _ _).mp e
    exact ⟨⟨s.1, Or.inl e'⟩,by simpa only [next,e',↓reduceIte] using ht,
      by simp [next,e']⟩
  · have le := hp _ ft
    have lt' := (skip_lt _ _ _).mp lt
    have tp : t ≤ p := Nat.le_of_not_lt (mt (skip_order _ _).mpr (Nat.not_lt.mpr le))
    have sp : skip t p = p+1 := ite_eq_right (Nat.not_lt.mpr tp)
    have a : Step (eraseVacancy t f) x p :=
      ⟨s.1, Or.inr ⟨hx,lt',fun i hi => (skip_le _ _ _).mp (hp _ hi)⟩⟩
    refine ⟨a,?_⟩
    simp only [next, ite_eq_right (Nat.ne_of_lt lt'), ite_eq_right (Nat.ne_of_lt lt)]
    exact ⟨tp, sp⟩

theorem lower_run {n t : Nat} {xs f h} (r : Run (n+1) xs f h) (ft : f t) :
    ∃ ys k, Run n ys (eraseVacancy t f) k ∧ xs = ys.map (skip t) ∧ h = k+1 ∧ t ≤ k := by
  induction xs generalizing f h with
  | nil =>
    cases r
    have le : t ≤ n := Nat.le_of_lt_succ ft
    rw [erase_initial le]
    exact ⟨[],n,Run.nil,rfl,rfl,le⟩
  | cons x xs ih =>
    cases r with
    | @add _ g k _ p a b =>
      obtain ⟨ys,l,u,eq,rfl,tl⟩ := ih a ft.1
      obtain ⟨y,z,rfl,rfl⟩ := step_preimage b ft
      obtain ⟨w,lo,up⟩ := lower_step b tl ft.1
      rw [erase_fill]
      exact ⟨y :: ys, next l y z, Run.add u w, by rw [eq, List.map_cons],up,lo⟩

theorem length_bound {n : Nat} {xs f h} (r : Run n xs f h) : xs.length ≤ n := by
  induction n generalizing xs f h with
  | zero =>
    cases r with
    | nil => exact Nat.le_refl _
    | @add _ g k _ p a b =>
      have v := run_bounds a
      have := v.2 p b.1
      omega
  | succ n ih =>
    cases r with
    | nil => exact Nat.zero_le _
    | add a b =>
      obtain ⟨ys,k,u,rfl,_,_⟩ := lower_run a b.1
      simpa only [List.length_cons,List.length_map] using Nat.succ_le_succ (ih u)

theorem no_free {n : Nat} {xs f h} (r : Run n xs f h) (len : xs.length = n) :
    ∀ t, ¬ f t := by
  intro t ft
  cases n with
  | zero =>
    have v := run_bounds r
    have ht := v.2 t ft
    omega
  | succ n =>
    obtain ⟨ys,k,u,rfl,_,_⟩ := lower_run r ft
    rw [List.length_map] at len
    have le := length_bound u
    omega

end Frustrated
