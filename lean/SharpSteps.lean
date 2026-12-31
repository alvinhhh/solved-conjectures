import SharpCounts

/-! An alternating series consists of injective projections followed by
period projections. A tail starts immediately after a period projection.
Every period in a sharp series is the full period group. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {H K L : AddSubgroup G} {A B : Set G}

theorem spread_eq (kl : K ≤ L) (p : L ≤ phase K A) : spread L A = spread K A := by
  apply Set.Subset.antisymm
  · rintro x ⟨a,ha,he⟩
    exact move_mem p (self_spread K A ha) he
  · rintro x ⟨a,ha,he⟩
    exact ⟨a,ha,kl he⟩

theorem phase_eq (kl : K ≤ L) (p : L ≤ phase K A) : phase L A = phase K A := by
  rw [phase,phase,spread_eq kl p]

theorem phase_small (h : (codes H A).Nonempty) (hc : H < common H A) :
    phase H A = H := by
  have le := le_phase H A
  rcases le.eq_or_lt with e|hl
  · exact e.symm
  obtain ⟨B,hB⟩ := h
  change Cover H A B at hB
  exact (hc.ne (no_common_period hl le_rfl (hB.project le le_rfl)).symm).elim

abbrev Tail (G : Type) [AddCommGroup G] := List (AddSubgroup G × AddSubgroup G)

def Valid (A : Set G) (H : AddSubgroup G) : Tail G → Prop
  | [] => H = ⊤
  | (K,L) :: t => H < K ∧ K < L ∧ Thin H K A ∧ L ≤ phase K A ∧ Valid A L t

def Driven (A : Set G) (H : AddSubgroup G) : Tail G → Prop
  | [] => H = ⊤
  | (K,L) :: t => H < K ∧ K < L ∧ K = common H A ∧ L = phase K A ∧ Driven A L t

noncomputable def weight (A : Set G) : Tail G → ℕ
  | [] => 1
  | (K,L) :: t => factor K L A * weight A t

abbrev Series (G : Type) [AddCommGroup G] := AddSubgroup G × Tail G

def Allowed (A : Set G) (s : Series G) := s.1 ≤ phase ⊥ A ∧ Valid A s.1 s.2

def Greedy (A : Set G) (s : Series G) := s.1 = phase ⊥ A ∧ Driven A s.1 s.2

noncomputable def bound (A : Set G) (s : Series G) := factor ⊥ s.1 A * weight A s.2

theorem Driven.valid {t : Tail G} (h : Driven A H t) : Valid A H t := by
  induction t generalizing H with
  | nil => exact h
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    rw [Driven] at h
    obtain ⟨hk,kl,e,f,u⟩ := h
    rw [Valid]
    have kt := lt_of_lt_of_le kl le_top
    have ht : Thin H K A := by
      rw [e] at kt ⊢
      exact thin_of_common_lt kt
    exact ⟨hk,kl,ht,f.le,ih u⟩

theorem Greedy.allowed {s : Series G} (h : Greedy A s) : Allowed A s :=
  ⟨h.1.le,h.2.valid⟩

variable [Finite G]

theorem weight_pos (A : Set G) (t : Tail G) : 0 < weight A t := by
  induction t with
  | nil => exact Nat.zero_lt_one
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    rw [weight]
    exact Nat.mul_pos (factor_pos _ _ _) ih

theorem Valid.le {t : Tail G} (h : Valid A H t) (ha : A.Nonempty) :
    weight A t ≤ count H A := by
  induction t generalizing H with
  | nil =>
    rw [Valid] at h
    rw [weight,h,count_top ha]
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    rw [Valid] at h
    obtain ⟨hk,kl,inj,p,u⟩ := h
    apply le_trans _ (count_ge hk.le inj)
    rw [weight,period_count kl.le p]
    exact Nat.mul_le_mul_left _ (ih u)

theorem Allowed.le {s : Series G} (h : Allowed A s) (ha : A.Nonempty) :
    bound A s ≤ count ⊥ A := by
  rw [bound,period_count bot_le h.1]
  exact Nat.mul_le_mul_left _ (h.2.le ha)


end SharpSeries
