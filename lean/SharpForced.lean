import SharpSteps

/-! Sharpness forces both kinds of projections. Conversely the two
prescribed choices give equality at each stage. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G]
variable {H K L : AddSubgroup G} {A : Set G} {t : Tail G} {s : Series G}

theorem Valid.nonempty (h : Valid A H t) (ha : A.Nonempty) : (codes H A).Nonempty :=
  count_pos_iff.mp (lt_of_lt_of_le (weight_pos _ _) (h.le ha))

theorem Valid.force (h : Valid A H t) (ha : A.Nonempty)
    (he : weight A t = count H A) : phase H A = H ∧ Driven A H t := by
  induction t generalizing H with
  | nil =>
    rw [Valid] at h
    exact ⟨by rw [h]; exact top_unique (le_phase _ _),h⟩
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    have nh := h.nonempty ha
    rw [Valid] at h
    obtain ⟨hk,kl,inj,p,u⟩ := h
    have ep := period_count kl.le p
    rw [weight] at he
    have eq : count H A = count K A := by
      apply le_antisymm _ (count_ge hk.le inj)
      rw [← he,ep]
      exact Nat.mul_le_mul_left _ (u.le ha)
    have head : K = common H A := by
      have incl := (count_eq hk.le inj).mp eq
      have same := common_congr ((codes_eq hk.le inj).mpr incl)
      obtain ⟨D,hD⟩ := u.nonempty ha
      exact (same.trans (no_common_period kl p hD)).symm
    have tail : weight A t = count L A :=
      Nat.mul_left_cancel (factor_pos K L A) (he.trans (eq.trans ep))
    obtain ⟨hL,dt⟩ := ih u tail
    have full : L = phase K A := hL.symm.trans (phase_eq kl.le p)
    rw [Driven]
    exact ⟨phase_small nh (head ▸ hk),hk,kl,head,full,dt⟩

theorem Driven.exact_count (h : Driven A H t) (ha : A.Nonempty) :
    weight A t = count H A := by
  induction t generalizing H with
  | nil =>
    rw [Driven] at h
    rw [h,weight,count_top ha]
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    have v := h.valid
    rw [Driven] at h
    rw [Valid] at v
    obtain ⟨hk,kl,e,p,u⟩ := h
    have inj := v.2.2.1
    rw [weight,ih u,(count_eq hk.le inj).mpr e.le,period_count kl.le p.le]

theorem Allowed.force (h : Allowed A s) (ha : A.Nonempty)
    (he : bound A s = count ⊥ A) : Greedy A s := by
  rw [bound,period_count bot_le h.1] at he
  obtain ⟨hp,hd⟩ := h.2.force ha (Nat.mul_left_cancel (factor_pos _ _ _) he)
  exact ⟨hp.symm.trans (phase_eq bot_le h.1),hd⟩

theorem Greedy.exact_count (h : Greedy A s) (ha : A.Nonempty) :
    bound A s = count ⊥ A := by
  rw [bound,h.2.exact_count ha,period_count bot_le h.1.le]

theorem sharp_iff_greedy (ha : A.Nonempty) (s : Series G) :
    Allowed A s ∧ bound A s = count ⊥ A ↔ Greedy A s :=
  ⟨fun h => h.1.force ha h.2,fun h => ⟨h.allowed,h.exact_count ha⟩⟩


end SharpSeries
