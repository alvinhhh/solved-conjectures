import SharpPrefix
import SharpSpan

/-! Each extension follows a finite path. At every nontrivial step the
old bound divides the new one with the explicit power multiplier. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {A : Set G} {m : ℕ} {s r : Series G}

inductive Ascent (A : Set G) (m : ℕ) : Series G → Series G → Prop
  | refl (s : Series G) : Ascent A m s s
  | step {s u r : Series G} : Allowed A u → family A s ⊆ family A u →
      Upgrade m (bound A s) (bound A u) → Ascent A m u r → Ascent A m s r

theorem Ascent.subset (p : Ascent A m s r) : family A s ⊆ family A r := by
  induction p with
  | refl => exact Set.Subset.rfl
  | step _ sub _ _ ih => exact Set.Subset.trans sub ih

theorem Ascent.dvd (p : Ascent A m s r) : bound A s ∣ bound A r := by
  induction p with
  | refl => exact dvd_refl _
  | step _ _ g _ ih => exact dvd_trans g.dvd ih

variable [Finite G]

theorem ascend (sp : Spacing G m) (hm : 2 ≤ m) (z : Spans A) (v : Allowed A s) :
    ∃ r, Allowed A r ∧ Reduced A r ∧ Ascent A m s r := by
  suffices h : ∀ n : ℕ, ∀ u : Series G, Allowed A u → count ⊥ A ≤ bound A u + n →
      ∃ r, Allowed A r ∧ Reduced A r ∧ Ascent A m u r by
    exact h (count ⊥ A) s v (Nat.le_add_left _ _)
  intro n
  induction n with
  | zero =>
    intro u hu e
    rw [Nat.add_zero] at e
    exact ⟨u,hu,maximizer_reduced z hu (fun _ hr => (hr.le z.nonempty).trans e),.refl u⟩
  | succ n ih =>
    intro u hu e
    rcases extend_series sp z hu with ok | ⟨w,hw,inc,g⟩
    · exact ⟨u,hu,ok,.refl u⟩
    · have le := (Nat.mul_le_mul_right (bound A u) hm).trans g.le
      have pos : 0 < bound A u := Nat.mul_pos (factor_pos _ _ _) (weight_pos _ _)
      obtain ⟨r,hr,tr,p⟩ := ih w hw (by omega)
      exact ⟨r,hr,tr,.step hw inc g p⟩

theorem reduced_multiple (z : Spans A) (v : Allowed A s) :
    ∃ r, Allowed A r ∧ Reduced A r ∧ family A s ⊆ family A r ∧ bound A s ∣ bound A r := by
  obtain ⟨r,hr,tr,p⟩ := ascend (spacing_two G) le_rfl z v
  exact ⟨r,hr,tr,p.subset,p.dvd⟩


end SharpSeries
