import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
A move is encoded by its effect on the pool, counting a prospective
reply by Bob. An opening of size r has effect r - 2. A pool move has
effect -2. Throughout the schedule at least one part is kept in reserve.
-/

namespace BobSchedule

/-- A normal step includes Bob's reply. A final effect that brings the
formal balance to -1 leaves Bob to play with an empty pool. -/
inductive Plays : ℤ → List ℤ → ℤ → Prop
  | empty (p : ℤ) (hp : 0 ≤ p) : Plays p [] p
  | reply {p d q : ℤ} {ds : List ℤ} (hp : 0 ≤ p) (hd : -2 ≤ d)
      (ha : d = -2 → 0 < p) (hb : 0 ≤ p + d) (rest : Plays (p + d) ds q) :
      Plays p (d :: ds) q
  | exhaust {p d : ℤ} (ha : (p = 1 ∧ d = -2) ∨ (p = 0 ∧ d = -1)) :
      Plays p [d] (-1)

private theorem tail_nonpos (xs : List ℤ) (h : ∀ x ∈ xs, x < 0) :
    xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    have hx := h x List.mem_cons_self
    have ht := ih (fun t hm => h t (List.mem_cons_of_mem _ hm))
    omega

/-- Below a negative step every remaining step decreases the balance. -/
private theorem down (ds : List ℤ) (h : ∀ d ∈ ds, -2 ≤ d ∧ d < 0)
    (p q : ℤ) (hp : 0 ≤ p) (hq : -1 ≤ q) (eq : p + ds.sum = q) :
    Plays p ds q := by
  induction ds generalizing p with
  | nil =>
    simp only [List.sum_nil, add_zero] at eq
    subst q
    exact .empty p hp
  | cons d ds ih =>
    obtain ⟨hlo, hhi⟩ := h d List.mem_cons_self
    have hds : ∀ t ∈ ds, -2 ≤ t ∧ t < 0 :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [List.sum_cons] at eq
    by_cases ok : 0 ≤ p + d
    · exact .reply hp hlo (by omega) ok (ih hds _ ok (by omega))
    · cases ds with
      | nil =>
        rw [List.sum_nil] at eq
        have : q = -1 := by omega
        rw [this]
        exact Plays.exhaust (p := p) (d := d) (by omega)
      | cons a tail =>
        have hneg := (hds a List.mem_cons_self).2
        have ht : tail.sum ≤ 0 := by
          exact tail_nonpos tail (fun t ht => (hds t (List.mem_cons_of_mem a ht)).2)
        rw [List.sum_cons] at eq
        omega

private theorem up (us ds : List ℤ) (hu : ∀ u ∈ us, 0 ≤ u)
    (hd : ∀ d ∈ ds, -2 ≤ d ∧ d < 0)
    (p q : ℤ) (hp : 0 ≤ p) (hq : -1 ≤ q) (eq : p + (us ++ ds).sum = q) :
    Plays p (us ++ ds) q := by
  induction us generalizing p with
  | nil => exact down ds hd p q hp hq eq
  | cons u us ih =>
    have h0 := hu u List.mem_cons_self
    rw [List.cons_append] at eq ⊢
    rw [List.sum_cons] at eq
    exact .reply hp (by omega) (by omega) (by omega)
      (ih (fun t ht => hu t (List.mem_cons_of_mem _ ht)) _ (by omega) (by omega))

private theorem split_moves (xs : List ℤ) (h : ∀ d ∈ xs, -2 ≤ d) :
    ∃ us ds : List ℤ, xs.Perm (us ++ ds) ∧
      (∀ u ∈ us, 0 ≤ u) ∧ (∀ d ∈ ds, -2 ≤ d ∧ d < 0) := by
  induction xs with
  | nil => exact ⟨[], [], .refl _, by simp, by simp⟩
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    obtain ⟨us, ds, perm, hu, hd⟩ := ih (fun d hmem => h d (List.mem_cons_of_mem _ hmem))
    by_cases pos : 0 ≤ x
    · refine ⟨x :: us, ds, perm.cons x, ?_, hd⟩
      intro u mem
      rcases List.mem_cons.mp mem with rfl | hm
      · exact pos
      · exact hu u hm
    · refine ⟨us, x :: ds, (perm.cons x).trans ?_, hu, ?_⟩
      · exact List.perm_middle.symm
      · intro d mem
        rcases List.mem_cons.mp mem with rfl | hm
        · exact ⟨hx, by omega⟩
        · exact hd d hm

/-- The balance criterion suffices for feasibility, including a singleton
played from zero or a pool move played from one at the end. -/
theorem schedule (p q : ℤ) (xs : List ℤ) (h : ∀ d ∈ xs, -2 ≤ d)
    (hp : 0 ≤ p) (hq : -1 ≤ q) (eq : p + xs.sum = q) :
    ∃ ys, xs.Perm ys ∧ Plays p ys q := by
  obtain ⟨us, ds, perm, hu, hd⟩ := split_moves xs h
  rw [perm.sum_eq] at eq
  exact ⟨_, perm, up us ds hu hd p q hp hq eq⟩

end BobSchedule

#print axioms BobSchedule.Plays
#print axioms BobSchedule.schedule
