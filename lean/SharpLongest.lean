import SharpBridges

/-! A sharp series contains at least as many pairs as any full series. The
comparison is simultaneous at every odd and even position. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {A : Set G} {H E : AddSubgroup G}
variable {t w : Tail G} {s r : Series G}

def Saturated (A : Set G) : Tail G → Prop
  | [] => True
  | (K,L)::u => L = phase K A ∧ Saturated A u

def Full (A : Set G) (s : Series G) : Prop :=
  Allowed A s ∧ s.1 = phase ⊥ A ∧ Saturated A s.2

def Below : Tail G → Tail G → Prop
  | _, [] => True
  | [], _ :: _ => False
  | (K,L) :: u, (U,V) :: v => K ≤ U ∧ L ≤ V ∧ Below u v

theorem Below.length (h : Below t w) : w.length ≤ t.length := by
  induction t generalizing w with
  | nil =>
    cases w with
    | nil => exact le_rfl
    | cons y ys => exact False.elim h
  | cons x xs ih =>
    cases w with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      obtain ⟨K,L⟩ := x
      obtain ⟨U,V⟩ := y
      rw [Below] at h
      exact Nat.succ_le_succ (ih h.2.2)

theorem Driven.saturated (h : Driven A H t) : Saturated A t := by
  induction t generalizing H with
  | nil => trivial
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    rw [Driven] at h
    exact ⟨h.2.2.2.1,ih h.2.2.2.2⟩

theorem Greedy.full (h : Greedy A s) : Full A s := ⟨h.allowed,h.1,h.2.saturated⟩

variable [Finite G]

theorem Driven.below (ha : A.Nonempty) (d : Driven A H t) (v : Valid A E w)
    (f : Saturated A w) (re : Reach A H E) : Below t w := by
  induction w generalizing t H E with
  | nil => cases t <;> trivial
  | cons a w ih =>
    obtain ⟨U,V⟩ := a
    rw [Valid] at v
    rw [Saturated] at f
    obtain ⟨eu,uv,inj,p,vw⟩ := v
    cases t with
    | nil =>
      rw [Driven] at d
      have ht : E = ⊤ := top_unique (d ▸ re.le)
      exact (eu.not_ge (ht.symm ▸ le_top)).elim
    | cons b t =>
      obtain ⟨K,L⟩ := b
      rw [Driven] at d
      obtain ⟨hk,kl,head,full,dt⟩ := d
      have ru := re.trans (reach_injection eu.le inj)
      obtain ⟨D,hD⟩ := vw.nonempty ha
      have ku : K ≤ U := by
        rw [head,← no_common_period uv p hD]
        exact ru.mono
      have lv : L ≤ V := by rw [full,f.1]; exact phase_mono A ku
      have rv := (ru.trans (reach_period uv.le p)).project hk.le head.le kl.le full.le lv
      rw [Below]
      exact ⟨ku,lv,ih dt vw f.2 rv⟩

theorem sharp_below (ha : A.Nonempty) (h : Allowed A s) (he : bound A s = count ⊥ A)
    (f : Full A r) : s.1 = r.1 ∧ Below s.2 r.2 := by
  have g := h.force ha he
  have e := g.1.trans f.2.1.symm
  refine ⟨e,g.2.below ha f.1.2 f.2.2 ?_⟩
  rw [e]
  exact Reach.refl A _

theorem sharp_longest (ha : A.Nonempty) (h : Allowed A s) (he : bound A s = count ⊥ A)
    (f : Full A r) : r.2.length ≤ s.2.length :=
  (sharp_below ha h he f).2.length


end SharpSeries
