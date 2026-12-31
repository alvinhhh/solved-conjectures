import SharpForced

/-! Uniqueness of the entire optimal series whenever an exact series exists.
No structure hypotheses on the finite abelian group are needed. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G]
variable {H : AddSubgroup G} {A : Set G} {s r : Series G} {t w : Tail G}

theorem Driven.unique (h : Driven A H t) (g : Driven A H w) : t = w := by
  induction t generalizing H w with
  | nil =>
    cases w with
    | nil => rfl
    | cons z w =>
      obtain ⟨K,L⟩ := z
      change H = ⊤ at h
      rw [Driven] at g
      exact (g.1.not_ge (by rw [h]; exact le_top)).elim
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    rw [Driven] at h
    cases w with
    | nil =>
      rw [Driven] at g
      exact (h.1.not_ge (by rw [g]; exact le_top)).elim
    | cons b w =>
      obtain ⟨U,V⟩ := b
      rw [Driven] at g
      obtain ⟨_,_,hk,hl,ht⟩ := h
      obtain ⟨_,_,hu,hv,hw⟩ := g
      have e : U = K := hu.trans hk.symm
      rw [e] at hv
      have f : V = L := hv.trans hl.symm
      rw [f] at hw
      rw [e,f,ih ht hw]

theorem Greedy.unique (h : Greedy A s) (g : Greedy A r) : s = r := by
  have e := h.1.trans g.1.symm
  have h₂ := g.2
  rw [← e] at h₂
  exact Prod.ext e (h.2.unique h₂)

variable [Finite G]

theorem sharp_unique (ha : A.Nonempty) (hs : Allowed A s) (hr : Allowed A r)
    (es : bound A s = count ⊥ A) (er : bound A r = count ⊥ A) : s = r :=
  (hs.force ha es).unique (hr.force ha er)

theorem strict_maximum (ha : A.Nonempty) (hs : Allowed A s)
    (es : bound A s = count ⊥ A) (hr : Allowed A r) (ne : r ≠ s) :
    bound A r < bound A s := by
  rw [es]
  exact lt_of_le_of_ne (hr.le ha) fun e => ne (sharp_unique ha hr hs e es)


end SharpSeries
