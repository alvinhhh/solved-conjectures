import Init

/-! From active-constraint certificates to elementary collapses.
Faces are predicates on the ground type. There are no decidability or order
assumptions on the ground type or on maximizers. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

namespace OptimalIntervals

abbrev Face (V : Type) := V → Prop
abbrev Family (V : Type) := Face V → Prop

variable {V Y : Type}

def Sub (s t : Face V) : Prop := ∀ i, s i → t i

theorem Sub.trans {s t u : Face V} (h : Sub s t) (g : Sub t u) : Sub s u :=
  fun i hi => g i (h i hi)

def Small (d : Nat) (s : Face V) : Prop :=
  ∃ xs : List V, xs.length ≤ d ∧ ∀ i, s i → i ∈ xs

def Remove (K : Family V) (s : Face V) : Family V :=
  fun u => K u ∧ ¬ Sub s u

/-- At each step the top face is the greatest coface of the bottom. -/
inductive Collapses (d : Nat) : Family V → Prop where
  | void {K : Family V} (h : ∀ s, ¬ K s) : Collapses d K
  | step {K : Family V} {s t : Face V}
      (size : Small d s) (hs : K s) (ht : K t) (st : Sub s t)
      (greatest : ∀ u, K u → Sub s u → Sub u t)
      (next : Collapses d (Remove K s)) : Collapses d K

/-- The preorder compares objective values. Distinct points can tie. -/
structure Model (V Y : Type) where
  allowed : Y → Prop
  meets : Y → Face V
  active : Y → Face V
  le : Y → Y → Prop
  total : ∀ x y, le x y ∨ le y x
  trans : ∀ x y z, le x y → le y z → le x z

namespace Model
variable (m : Model V Y)

def Feasible (s : Face V) (y : Y) : Prop := m.allowed y ∧ Sub s (m.meets y)
def K : Family V := fun s => ∃ y, m.Feasible s y

theorem downward {s t : Face V} (hs : m.K s) (ts : Sub t s) : m.K t := by
  obtain ⟨y, hy, sub⟩ := hs
  exact ⟨y, hy, ts.trans sub⟩

/-- A candidate point at least as good as the optimum must coincide with it.
The last field is the same certificate with just the binding bounds retained. -/
structure Cert (opt : Face V → Y) (d : Nat) : Prop where
  feasible : ∀ s, m.K s → m.Feasible s (opt s)
  unique : ∀ s, m.K s → ∀ z, m.Feasible s z → m.le (opt s) z → z = opt s
  binding : ∀ s, m.K s → Sub (m.active (opt s)) s
  size : ∀ s, m.K s → Small d (m.active (opt s))
  restricted : ∀ s, m.K s → ∀ z, m.Feasible (m.active (opt s)) z →
      m.le (opt s) z → z = opt s

variable {m} {opt : Face V → Y} {d : Nat}

theorem Cert.interval (c : m.Cert opt d) (s : Face V) (hs : m.K s) (t : Face V) :
    (m.K t ∧ opt t = opt s) ↔ Sub (m.active (opt s)) t ∧ Sub t (m.meets (opt s)) := by
  constructor
  · rintro ⟨ht, e⟩
    rw [← e]
    exact ⟨c.binding t ht, (c.feasible t ht).2⟩
  · rintro ⟨bt, tu⟩
    have f : m.Feasible t (opt s) := ⟨(c.feasible s hs).1, tu⟩
    have ht : m.K t := ⟨opt s, f⟩
    refine ⟨ht, ?_⟩
    rcases m.total (opt s) (opt t) with h|h
    · have g := c.feasible t ht
      exact c.restricted s hs _ ⟨g.1, bt.trans g.2⟩ h
    · exact (c.unique t ht _ f h).symm

private theorem least (m : Model V Y) (opt : Face V → Y) (J : Family V)
    (xs : List (Face V)) (h : ∃ s, s ∈ xs ∧ J s) :
    ∃ s, J s ∧ ∀ t, t ∈ xs → J t → m.le (opt s) (opt t) := by
  induction xs with
  | nil =>
    obtain ⟨s, hs, _⟩ := h
    exact False.elim (List.not_mem_nil hs)
  | cons a xs ih =>
    by_cases g : ∃ s, s ∈ xs ∧ J s
    · obtain ⟨s, js, low⟩ := ih g
      by_cases ja : J a
      · rcases m.total (opt a) (opt s) with e|e
        · refine ⟨a, ja, ?_⟩
          intro t ht jt
          rcases List.mem_cons.mp ht with rfl|hx
          · exact (m.total _ _).elim id id
          · exact m.trans _ _ _ e (low t hx jt)
        · refine ⟨s, js, ?_⟩
          intro t ht jt
          rcases List.mem_cons.mp ht with rfl|hx
          · exact e
          · exact low t hx jt
      · refine ⟨s, js, ?_⟩
        intro t ht jt
        rcases List.mem_cons.mp ht with rfl|hx
        · exact False.elim (ja jt)
        · exact low t hx jt
    · obtain ⟨s, hs, js⟩ := h
      have sa := (List.mem_cons.mp hs).resolve_right (fun hx => g ⟨s, hx, js⟩)
      subst s
      refine ⟨a, js, ?_⟩
      intro t ht jt
      have ta := (List.mem_cons.mp ht).resolve_right (fun hx => g ⟨t, hx, jt⟩)
      subst t
      exact (m.total _ _).elim id id
/-- At every iteration the remaining family is a union of optimizer classes.
Selecting a minimum-valued class leaves its largest face as the greatest
remaining coface of its active set, even in the presence of ties. -/
private theorem reduce (c : m.Cert opt d) (n : Nat) (J : Family V)
    (inside : ∀ s, J s → m.K s)
    (whole : ∀ s, J s → ∀ t, m.K t → opt t = opt s → J t)
    (xs : List (Face V)) (cover : ∀ s, J s → s ∈ xs) (len : xs.length ≤ n) :
    Collapses d J := by
  classical
  induction n generalizing J xs with
  | zero =>
    apply Collapses.void
    intro s js
    have h := List.length_pos_of_mem (cover s js)
    omega
  | succ n ih =>
    by_cases ex : ∃ s, J s
    · obtain ⟨s, js, low⟩ := least m opt J xs
        (by obtain ⟨t, jt⟩ := ex; exact ⟨t, cover t jt, jt⟩)
      have hs := inside s js
      let a := m.active (opt s)
      let b := m.meets (opt s)
      have ab : Sub a b := (c.binding s hs).trans (c.feasible s hs).2
      have ja : J a := by
        have h := (c.interval s hs a).mpr ⟨fun _ h => h, ab⟩
        exact whole s js a h.1 h.2
      have jb : J b := by
        have h := (c.interval s hs b).mpr ⟨ab, fun _ h => h⟩
        exact whole s js b h.1 h.2
      have same : ∀ t, J t → Sub a t → opt t = opt s := by
        intro t jt at'
        have ft := c.feasible t (inside _ jt)
        exact c.restricted s hs (opt t) ⟨ft.1, at'.trans ft.2⟩ (low t (cover t jt) jt)
      refine Collapses.step (c.size s hs) ja jb ab ?_ ?_
      · intro t jt sub
        exact ((c.interval s hs t).mp ⟨inside _ jt, same t jt sub⟩).2
      · apply ih (Remove J a) (fun t ht => inside t ht.1) _ (xs.erase s)
        · intro t ht
          have ne : t ≠ s := by
            intro e
            subst t
            exact ht.2 (c.binding s hs)
          exact (List.mem_erase_of_ne ne).mpr (cover t ht.1)
        · have eq := (List.perm_cons_erase (cover s js)).length_eq
          rw [List.length_cons] at eq
          omega
        · intro t ht u ku e
          have ju := whole t ht.1 u ku e
          refine ⟨ju, fun au => ht.2 ?_⟩
          exact ((c.interval s hs t).mp ⟨inside _ ht.1, e.symm.trans (same u ju au)⟩).1
    · exact .void (fun s h => ex ⟨s, h⟩)

/-- It suffices to enumerate a superset of the feasible faces. -/
theorem Cert.collapses (c : m.Cert opt d)
    (xs : List (Face V)) (cover : ∀ s, m.K s → s ∈ xs) : Collapses d m.K :=
  reduce c xs.length m.K (fun _ h => h) (fun _ _ _ h _ => h) xs cover (Nat.le_refl _)


end Model
end OptimalIntervals
