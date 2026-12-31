import SharpWitness
import SharpSearch

/-! Simultaneous compatibility has just two obstructions. With neither,
one can choose the smallest possible last kernel. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G] {A : Set G} {C : Set (Set G)}
variable {H : AddSubgroup G}

theorem FreePath.complete_tail (f : FreePath A C) (g : Supplied A C)
    (base : hull C < ⊤ ∨ Spans A) (hs : H < hull C)
    (p : phase H A ⊓ hull C = H) (h : Together A C H) :
    ∃ t, Valid A H t ∧ Retains C H t ∧ Ends t (hull C) := by
  suffices run : ∀ n : ℕ, ∀ E : AddSubgroup G, Nat.card (hull C) ≤ Nat.card E + n →
      E < hull C → phase E A ⊓ hull C = E → Together A C E →
      ∃ t, Valid A E t ∧ Retains C E t ∧ Ends t (hull C) by
    exact run (Nat.card (hull C)) H (Nat.le_add_left _ _) hs p h
  intro n
  induction n with
  | zero =>
    intro E le es _ _
    exact ((card_strict es).not_ge (by simpa only [Nat.add_zero] using le)).elim
  | succ n ih =>
    intro E le es q c
    have ej := f.next_joint g es q
    have thin := c.thin g.1
    have jc := c.inject ej.le le_rfl
    rcases (g.joint_le_hull es.le).eq_or_lt with e | js
    · have small : hull C < ⊤ := by
        rcases base with s | z
        · exact s
        · exact lt_of_le_of_ne le_top fun eq => thin.no_top z ej (e.trans eq)
      rw [e] at ej thin
      refine ⟨[(hull C,⊤)],?_,?_,[],rfl⟩
      · rw [Valid,Valid]
        exact ⟨ej,small,thin,g.fills.ge,rfl⟩
      · exact (Retains.step ej.le).mpr ⟨e.ge,fun _ _ => trivial⟩
    · have jt := f.next_tile g js
      have ts := jc.cap_lt js
      have up := card_strict (ej.trans jt)
      obtain ⟨t,v,r,w,ew⟩ := ih _ (by omega) ts (cap_closed A js.le)
        (jc.period jt.le inf_le_left)
      refine ⟨(joint E C,phase (joint E C) A ⊓ hull C)::t,?_,?_,
        (joint E C,phase (joint E C) A ⊓ hull C)::w,?_⟩
      · rw [Valid]
        exact ⟨ej,jt,thin,inf_le_left,v⟩
      · exact (Retains.step ej.le).mpr ⟨le_rfl,r⟩
      · rw [ew]
        rfl

theorem FreePath.realize (f : FreePath A C) (g : Supplied A C)
    (a : A ≠ Set.univ) (base : hull C < ⊤ ∨ Spans A) :
    ∃ s, Allowed A s ∧ C ⊆ family A s ∧ Ends s.2 (hull C) := by
  have hs := g.together.cap_lt (g.nontrivial a)
  have p := cap_closed A (show ⊥ ≤ hull C from bot_le)
  obtain ⟨t,v,r,endp⟩ := f.complete_tail g base hs p
    (g.together.period bot_le inf_le_left)
  exact ⟨(phase ⊥ A ⊓ hull C,t),⟨inf_le_left,v⟩,fun B hb => ⟨g.2 hb,r B hb⟩,endp⟩

theorem compatible_iff (g : Supplied A C) (a : A ≠ Set.univ) :
    Compatible A C ↔ hull C < ⊤ ∧ FreePath A C := by
  refine ⟨fun h => ⟨h.hull_lt g a,h.free⟩,?_⟩
  rintro ⟨hs,f⟩
  obtain ⟨s,v,sub,_⟩ := f.realize g a (Or.inl hs)
  exact ⟨s,v,sub⟩

theorem compatible_generating (g : Supplied A C) (a : A ≠ Set.univ)
    (z : Spans A) : Compatible A C ↔ FreePath A C := by
  refine ⟨Compatible.free,fun f => ?_⟩
  obtain ⟨s,v,sub,_⟩ := f.realize g a (Or.inr z)
  exact ⟨s,v,sub⟩

theorem least_kernel (g : Supplied A C) (a : A ≠ Set.univ) (h : Compatible A C) :
    (∃ s, Allowed A s ∧ C ⊆ family A s ∧ Ends s.2 (hull C)) ∧
    (∀ s K, Allowed A s → C ⊆ family A s → Ends s.2 K → hull C ≤ K) := by
  refine ⟨h.free.realize g a (Or.inl (h.hull_lt g a)),?_⟩
  intro s K v sub e
  exact (v.2.last_kernel (fun _ hb => (sub hb).2) (g.together.period bot_le v.1) e).1


end SharpSeries
