import SharpSearch
import SharpCyclic
import SharpMaximal
import SharpShift

/-! Exactness, comparison and optimization of alternating subgroup bounds. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G]
variable {A : Set G} {s : Series G} {m : ℕ}

theorem exact_candidate (ha : A.Nonempty) (v : Allowed A s) :
    bound A s = count ⊥ A ↔ s = candidate A := by
  constructor
  · intro e
    exact (v.force ha e).candidate_eq.symm
  · rintro rfl
    exact Greedy.exact_count (s := candidate A) ⟨rfl,walk_valid v.2⟩ ha

theorem dichotomy (ha : A.Nonempty) (spacing : Spacing G m) :
    (¬ Allowed A (candidate A) ∧
      ∀ r : Series G, Allowed A r → bound A r < count ⊥ A) ∨
    (Allowed A (candidate A) ∧ bound A (candidate A) = count ⊥ A ∧
      (∀ r, Allowed A r → r ≠ candidate A → m * bound A r ≤ count ⊥ A) ∧
      (∀ r, Full A r → (candidate A).1 = r.1 ∧ Below (candidate A).2 r.2)) := by
  by_cases h : Allowed A (candidate A)
  · have e := (exact_candidate ha h).mpr rfl
    exact Or.inr ⟨h,e,fun _ hr ne => series_gap spacing ha h e hr ne,
      fun _ hr => sharp_below ha h e hr⟩
  · left
    refine ⟨h,fun r hr => lt_of_le_of_ne (hr.le ha) ?_⟩
    intro he
    exact h ((candidate_iff ha).mpr ⟨r,hr,he⟩)

theorem optimum (z : Spans A) (spacing : Spacing G m) (v : Allowed A s) :
    ∃ r, Best A r ∧ Reduced A r ∧ Agrees A r.1 r.2 ∧
      ∀ u, Allowed A u → ¬ Reduced A u → m * bound A u ≤ bound A r := by
  obtain ⟨r,h⟩ := exists_best z.nonempty v
  exact ⟨r,h,h.reduced z,(h.agrees z).2,fun _ hu bad => h.loss spacing z hu bad⟩

theorem cyclic_optimum [IsAddCyclic G] (z : Spans A) (v : Allowed A s) :
    ∃ r, Best A r ∧ Reduced A r ∧ Agrees A r.1 r.2 ∧
      ∀ u, Allowed A u → ¬ Reduced A u → 3 * bound A u ≤ bound A r :=
  optimum z (spacing_three G) v

theorem divisor_of_exact_count {r : Series G} (ha : A.Nonempty)
    (v : Allowed A s) (e : bound A s = count ⊥ A) (u : Allowed A r) :
    bound A r ∣ count ⊥ A := by
  obtain ⟨a,ha⟩ := ha
  have eq : count ⊥ (shift a A) = count ⊥ A := by rw [count,shift_codes,count]
  have he : bound (shift a A) s = count ⊥ (shift a A) := by rw [shift_bound v ha,e,eq]
  have d := sharp_divides (shift_zero ha) (v.shifted a) he (u.shifted a)
  rwa [eq,shift_bound u ha] at d

theorem normalized_classification (z : Spans A) (v : Allowed A s) :
    (Reduced A s ↔ ∀ r, Allowed A r → family A s ⊆ family A r → s = r) ∧
    (∃ r, Allowed A r ∧ Reduced A r ∧ family A s ⊆ family A r ∧ bound A s ∣ bound A r) := by
  refine ⟨⟨?_,?_⟩,reduced_multiple z v⟩
  · intro h r hr sub
    exact MaxFamily.only z v ((maximal_iff z v).mpr h) hr sub
  · intro h
    apply (maximal_iff z v).mp
    intro r hr sub
    rw [h r hr sub]


end SharpSeries
