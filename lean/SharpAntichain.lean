import SharpOptimize
import SharpFirst

/-! Family inclusion forces equality for two reduced series, whether
or not either series counts all complements. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G] {H : AddSubgroup G}
variable {A : Set G} {t w : Tail G} {s r : Series G}

theorem Trim.eq_of_subset (ha : A.Nonempty) (v : Valid A H t) (u : Valid A H w)
    (tr : Trim A H t) (tw : Trim A H w)
    (sub : retained H A t ⊆ retained H A w) : t = w := by
  induction t generalizing H w with
  | nil =>
    rw [Valid] at v
    cases w with
    | nil => rfl
    | cons b w =>
      obtain ⟨U,V⟩ := b
      rw [Valid] at u
      exact (u.1.not_ge (by rw [v]; exact le_top)).elim
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    cases w with
    | nil =>
      rw [Valid] at u
      rw [Valid] at v
      exact (v.1.not_ge (by rw [u]; exact le_top)).elim
    | cons b w =>
      obtain ⟨U,V⟩ := b
      have le := reverse_inclusion ha v u sub
      rw [retained_eq v,retained_eq u] at sub
      rw [Trim] at tr
      rw [Trim] at tw
      rw [Valid] at v
      rw [Valid] at u
      obtain ⟨hu,uv,_,p,vw⟩ := u
      obtain ⟨_,kl,_,q,vt⟩ := v
      have e : U = K := le.eq_or_lt.resolve_right
        fun lt => tr.2.1 U hu lt (lt_of_lt_of_le uv p)
      subst U
      have f : V = L := tw.1.trans tr.1.symm
      subst V
      have tail := through_mono kl.le q sub
      rw [ih vt vw tr.2.2 tw.2.2 tail]

theorem Reduced.eq_of_subset (ha : A.Nonempty) (v : Allowed A s) (u : Allowed A r)
    (rs : Reduced A s) (rr : Reduced A r) (sub : family A s ⊆ family A r) : s = r := by
  have e := rs.1.trans rr.1.symm
  rw [family_eq v,family_eq u,← e] at sub
  have h := through_mono bot_le v.1 sub
  have vt := u.2
  have tw := rr.2
  rw [← e] at vt tw
  exact Prod.ext e (Trim.eq_of_subset ha v.2 vt rs.2 tw h)


end SharpSeries
