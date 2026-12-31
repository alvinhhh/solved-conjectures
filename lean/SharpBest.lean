import SharpOptimize

/-! The reduced search realizes a maximum whenever a series exists.
Each omitted series loses the full spacing factor, even in the absence
of a series attaining the complement count. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G]
variable {A : Set G} {s r : Series G} {m : ℕ}

def Best (A : Set G) (s : Series G) : Prop :=
  Allowed A s ∧ ∀ r, Allowed A r → bound A r ≤ bound A s

theorem exists_best (ha : A.Nonempty) (v : Allowed A s) :
    ∃ r, Best A r := by
  suffices h : ∀ n : ℕ, ∀ r : Series G, Allowed A r →
      count ⊥ A ≤ bound A r + n → ∃ u, Best A u by
    exact h (count ⊥ A) s v (Nat.le_add_left _ _)
  intro n
  induction n with
  | zero =>
    intro r hr e
    rw [Nat.add_zero] at e
    exact ⟨r,hr,fun _ hu => (hu.le ha).trans e⟩
  | succ n ih =>
    intro r hr e
    by_cases best : ∀ u, Allowed A u → bound A u ≤ bound A r
    · exact ⟨r,hr,best⟩
    · have rise : ∃ u, Allowed A u ∧ bound A r < bound A u := by
        by_contra h
        exact best fun u hu => le_of_not_gt fun gt => h ⟨u,hu,gt⟩
      obtain ⟨u,hu,gt⟩ := rise
      exact ih u hu (by omega)

theorem Best.reduced (h : Best A s) (z : Spans A) : Reduced A s :=
  maximizer_reduced z h.1 h.2

theorem Best.loss (h : Best A s) (spacing : Spacing G m) (z : Spans A)
    (v : Allowed A r) (bad : ¬ Reduced A r) : m * bound A r ≤ bound A s := by
  rcases improve_series spacing z v with ok | ⟨u,hu,g⟩
  · exact (bad ok).elim
  · exact g.trans (h.2 u hu)

theorem best_iff_reduced (z : Spans A) (v : Allowed A s) :
    Best A s ↔ Reduced A s ∧ ∀ r, Allowed A r → Reduced A r → bound A r ≤ bound A s := by
  refine ⟨fun h => ⟨h.reduced z,fun r hr _ => h.2 r hr⟩,?_⟩
  intro h
  obtain ⟨u,hu⟩ := exists_best z.nonempty v
  exact ⟨v,fun r hr => (hu.2 r hr).trans (h.2 u hu.1 (hu.reduced z))⟩


end SharpSeries
