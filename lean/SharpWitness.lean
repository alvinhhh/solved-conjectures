import SharpCap

/-! No series that retains a collection can cross a proper common
fixed point. Its last injection must contain the span of the codes. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {A : Set G} {C : Set (Set G)}
variable {H K L V : AddSubgroup G} {t : Tail G}

def Retains (C : Set (Set G)) (H : AddSubgroup G) (t : Tail G) : Prop :=
  ∀ B ∈ C, Keeps B H t

def Ends (t : Tail G) (K : AddSubgroup G) : Prop :=
  ∃ w : Tail G, t = w ++ [(K,⊤)]

theorem Retains.step (hk : H ≤ K) :
    Retains C H ((K,L)::t) ↔ K ≤ joint H C ∧ Retains C L t := by
  rw [joint_test hk]
  constructor
  · intro h
    exact ⟨fun B hb => (h B hb).1,fun B hb => (h B hb).2⟩
  · rintro ⟨e,r⟩ B hb
    exact ⟨e B hb,r B hb⟩

theorem Valid.fixed (v : Valid A H t) (r : Retains C H t) (hv : H ≤ V)
    (p : phase V A ≤ V) (q : joint V C ≤ V) : V = ⊤ := by
  induction t generalizing H with
  | nil =>
    rw [Valid] at v
    exact top_unique (v ▸ hv)
  | cons a t ih =>
    obtain ⟨I,J⟩ := a
    rw [Valid] at v
    obtain ⟨hi,_,_,pj,u⟩ := v
    obtain ⟨qi,w⟩ := (Retains.step hi.le).mp r
    have iv := qi.trans ((joint_mono C hv).trans q)
    exact ih u w (pj.trans ((phase_mono A iv).trans p))

theorem Compatible.free (h : Compatible A C) : FreePath A C := by
  obtain ⟨s,v,sub⟩ := h
  intro V p q
  have hv := v.1.trans ((phase_mono A (show ⊥ ≤ V from bot_le)).trans p)
  exact v.2.fixed (fun _ hb => (sub hb).2) hv p q

theorem Valid.last_kernel (v : Valid A H t) (r : Retains C H t)
    (h : Together A C H) (e : Ends t K) : hull C ≤ K ∧ K < ⊤ := by
  obtain ⟨w,rfl⟩ := e
  induction w generalizing H with
  | nil =>
    rw [List.nil_append,Valid] at v
    rw [List.nil_append] at r
    have y := h.inject v.1.le ((Retains.step v.1.le).mp r).1
    exact ⟨y.bound (le_top.trans v.2.2.2.1),v.2.1⟩
  | cons a w ih =>
    obtain ⟨I,J⟩ := a
    rw [List.cons_append,Valid] at v
    rw [List.cons_append] at r
    obtain ⟨hi,ij,_,p,u⟩ := v
    obtain ⟨qi,t'⟩ := (Retains.step hi.le).mp r
    have hJ := (h.inject hi.le qi).period ij.le p
    apply ih (H := J) <;> assumption

theorem Valid.has_end (v : Valid A H t) (ne : t ≠ []) : ∃ K, Ends t K := by
  induction t generalizing H with
  | nil => exact (ne rfl).elim
  | cons a t ih =>
    obtain ⟨I,J⟩ := a
    rw [Valid] at v
    have u := v.2.2.2.2
    by_cases e : t = []
    · subst t
      rw [Valid] at u
      exact ⟨I,[],by rw [u]; rfl⟩
    obtain ⟨K,w,ew⟩ := ih u e
    exact ⟨K,(I,J)::w,by rw [ew]; rfl⟩

theorem Compatible.hull_lt (h : Compatible A C) (g : Supplied A C)
    (a : A ≠ Set.univ) : hull C < ⊤ := by
  obtain ⟨s,v,sub⟩ := h
  have t : s.2 ≠ [] := by
    intro e
    have v' := v.2
    rw [e,Valid] at v'
    have q := v.1
    rw [v'] at q
    exact (g.nontrivial a).not_ge (g.together.bound (le_top.trans q))
  obtain ⟨K,last⟩ := v.2.has_end t
  have r : Retains C s.1 s.2 := fun _ hb => (sub hb).2
  obtain ⟨sk,kg⟩ := v.2.last_kernel r (g.together.period bot_le v.1) last
  exact lt_of_le_of_lt sk kg


end SharpSeries
