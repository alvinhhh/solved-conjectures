import SharpExchange
import SharpLongest

/-! A series outside the reduced search space can be replaced with one
at least twice as large. This applies without an exact series. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G]
variable {H L : AddSubgroup G} {A : Set G} {t : Tail G} {s : Series G} {m : ℕ}

def Trim (A : Set G) (L : AddSubgroup G) : Tail G → Prop
  | [] => True
  | (K,V)::u => V = phase K A ∧ Essential A L K ∧ Trim A V u

def Reduced (A : Set G) (s : Series G) : Prop :=
  s.1 = phase ⊥ A ∧ Trim A s.1 s.2

theorem Trim.saturated (tr : Trim A L t) : Saturated A t := by
  induction t generalizing L with
  | nil => trivial
  | cons a u ih =>
    obtain ⟨K,V⟩ := a
    rw [Trim] at tr
    rw [Saturated]
    exact ⟨tr.1,ih tr.2.2⟩

theorem Reduced.full (h : Reduced A s) (v : Allowed A s) : Full A s :=
  ⟨v,h.1,h.2.saturated⟩

variable [Finite G]

theorem improve_tail (spacing : Spacing G m) (z : Spans A) (hl : H ≤ L)
    (p : L ≤ phase H A) (v : Valid A L t) :
    (L = phase H A ∧ Trim A L t) ∨
    ∃ T w, L ≤ T ∧ T ≤ phase H A ∧ Valid A T w ∧
      Expands L t T w ∧ Upgrade m (factor H L A * weight A t) (factor H T A * weight A w) := by
  induction t generalizing H L with
  | nil =>
    rw [Valid] at v
    exact Or.inl ⟨le_antisymm p (by rw [v]; exact le_top),trivial⟩
  | cons a u ih =>
    obtain ⟨K,V⟩ := a
    rw [Valid] at v
    obtain ⟨lk,kv,i,q,vu⟩ := v
    rcases ih kv.le q vu with ⟨full,tu⟩ | ⟨W,r,vw,qw,vr,keep,g⟩
    · rcases p.eq_or_lt with e|lt
      · by_cases h : Essential A L K
        · left
          rw [Trim]
          exact ⟨e,full,h,tu⟩
        · right
          have bad : ∃ E, L < E ∧ E < K ∧ E < phase E A := by
            by_contra hn
            exact h (fun E le ek pe => hn ⟨E,le,ek,pe⟩)
          obtain ⟨E,le,ek,pe⟩ := bad
          obtain ⟨w,vw,keep,g⟩ := insert_step spacing z i full vu le ek pe
          exact ⟨L,w,le_rfl,p,vw,keep,g.scale _⟩
      · right
        obtain ⟨w,vw,keep,g⟩ := exchange_step spacing z hl lt le_rfl lk i full vu
        exact ⟨_,w,lt.le,le_rfl,vw,keep,g⟩
    · right
      refine ⟨L,(K,W)::r,le_rfl,p,?_,?_,?_⟩
      · rw [Valid]
        exact ⟨lk,lt_of_lt_of_le kv vw,i,qw,vr⟩
      · intro B h
        rw [Keeps] at h ⊢
        exact ⟨h.1,keep B h.2⟩
      · rw [weight,weight]
        exact g.scale _

theorem extend_series (spacing : Spacing G m) (z : Spans A) (v : Allowed A s) :
    Reduced A s ∨ ∃ r, Allowed A r ∧ family A s ⊆ family A r ∧
      Upgrade m (bound A s) (bound A r) := by
  rcases improve_tail spacing z bot_le v.1 v.2 with h | ⟨T,w,_,p,vw,keep,g⟩
  · exact Or.inl h
  · exact Or.inr ⟨(T,w),⟨p,vw⟩,fun B h => ⟨h.1,keep B h.2⟩,g⟩

theorem improve_series (spacing : Spacing G m) (z : Spans A) (v : Allowed A s) :
    Reduced A s ∨ ∃ r, Allowed A r ∧ m * bound A s ≤ bound A r := by
  rcases extend_series spacing z v with h | ⟨r,vr,_,g⟩
  · exact Or.inl h
  · exact Or.inr ⟨r,vr,g.le⟩

theorem maximizer_reduced (z : Spans A) (v : Allowed A s)
    (best : ∀ r, Allowed A r → bound A r ≤ bound A s) : Reduced A s := by
  rcases improve_series (spacing_two G) z v with h | ⟨r,vr,g⟩
  · exact h
  · have pos : 0 < bound A s := Nat.mul_pos (factor_pos _ _ _) (weight_pos _ _)
    have e := g.trans (best r vr)
    omega


end SharpSeries
