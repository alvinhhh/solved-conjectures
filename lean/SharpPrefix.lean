import SharpBest

/-! A local common-period test forces the next pair at every stage of
a maximizing series where the two strict inclusions hold. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G]
variable {A : Set G} {H K V : AddSubgroup G} {s : Series G} {t : Tail G}

def Agrees (A : Set G) (H : AddSubgroup G) : Tail G → Prop
  | [] => True
  | (K,V)::u =>
    (H < common H A → common H A < phase (common H A) A →
      K = common H A ∧ V = phase (common H A) A) ∧ Agrees A V u

theorem kernel_le (ha : A.Nonempty) (v : Valid A H ((K,V)::t)) :
    common H A ≤ K := by
  rw [Valid] at v
  obtain ⟨hk,kv,inj,p,vt⟩ := v
  obtain ⟨D,hD⟩ := vt.nonempty ha
  have h := (reach_injection hk.le inj).mono
  exact h.trans (no_common_period kv p hD).le

theorem Trim.agrees (ha : A.Nonempty) (tr : Trim A H t) (v : Valid A H t) :
    Agrees A H t := by
  induction t generalizing H with
  | nil => trivial
  | cons a u ih =>
    obtain ⟨K,V⟩ := a
    have le := kernel_le ha v
    rw [Valid] at v
    rw [Trim] at tr
    rw [Agrees]
    refine ⟨?_,ih tr.2.2 v.2.2.2.2⟩
    intro lt step
    have e : common H A = K := le.eq_or_lt.resolve_right fun h => tr.2.1 _ lt h step
    exact ⟨e.symm,by rw [e]; exact tr.1⟩

theorem Best.agrees (h : Best A s) (z : Spans A) :
    s.1 = phase ⊥ A ∧ Agrees A s.1 s.2 :=
  ⟨(h.reduced z).1,(h.reduced z).2.agrees z.nonempty h.1.2⟩


end SharpSeries
