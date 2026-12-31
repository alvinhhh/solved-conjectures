import SharpKeep

/-! A family is reconstructed one step at a time. Across an injection
a surviving complement already has the larger period group. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {H K L : AddSubgroup G}
variable {A B D : Set G} {t : Tail G} {s : Series G}

def retained (H : AddSubgroup G) (A : Set G) (t : Tail G) : Set (Set G) :=
  {B | Cover H A B ∧ Keeps B H t}

def through (K L : AddSubgroup G) (A : Set G) (t : Tail G) : Set (Set G) :=
  {B | Cover K A B ∧ Keeps (spread L B) L t}

theorem Valid.projects (h : Valid A H t) (kh : K ≤ H) (B : Set G) :
    Keeps (spread K B) H t ↔ Keeps B H t := by
  induction t generalizing H with
  | nil => exact Iff.rfl
  | cons a t ih =>
    obtain ⟨U,V⟩ := a
    rw [Valid] at h
    obtain ⟨hu,uv,_,_,v⟩ := h
    have ku := kh.trans hu.le
    rw [Keeps,Keeps,spread_twice kh,spread_twice ku,ih v (ku.trans uv.le)]

theorem family_eq (v : Allowed A s) : family A s = through ⊥ s.1 A s.2 := by
  ext B
  change (Cover ⊥ A B ∧ Keeps B s.1 s.2) ↔ (Cover ⊥ A B ∧ Keeps (spread s.1 B) s.1 s.2)
  rw [v.2.projects le_rfl]

theorem retained_eq (v : Valid A H ((K,L)::t)) :
    retained H A ((K,L)::t) = through K L A t := by
  rw [Valid] at v
  obtain ⟨hk,_,i,_,u⟩ := v
  ext B
  change (Cover H A B ∧ Keeps B H ((K,L)::t)) ↔
    (Cover K A B ∧ Keeps (spread L B) L t)
  rw [Keeps,u.projects le_rfl]
  constructor
  · rintro ⟨c,e,h⟩
    have eq : spread K B = B := e.symm.trans
      (Set.Subset.antisymm (spread_le c.stable) (self_spread _ _))
    have stable : K ≤ per B := by
      have a := le_phase K B
      rw [phase,eq] at a
      exact a
    exact ⟨c.enlarge hk.le stable,h⟩
  · rintro ⟨c,h⟩
    refine ⟨c.restrict hk.le i,?_,h⟩
    exact Set.Subset.antisymm
      (Set.Subset.trans (spread_le (hk.le.trans c.stable)) (self_spread _ _))
      (Set.Subset.trans (spread_le c.stable) (self_spread _ _))

theorem through_project (kl : K ≤ L) (p : L ≤ phase K A)
    (h : B ∈ through K L A t) : spread L B ∈ retained L A t :=
  ⟨h.1.project kl p,h.2⟩

theorem through_lift (kl : K ≤ L) (p : L ≤ phase K A)
    (h : D ∈ retained L A t) : ∃ B ∈ through K L A t, spread L B = D := by
  obtain ⟨B,c,e⟩ := (reach_period kl p).lifts D h.1
  exact ⟨B,⟨c,by rw [e]; exact h.2⟩,e⟩

theorem through_mono {w : Tail G} (kl : K ≤ L) (p : L ≤ phase K A)
    (sub : through K L A t ⊆ through K L A w) : retained L A t ⊆ retained L A w := by
  intro D h
  obtain ⟨B,hB,rfl⟩ := through_lift kl p h
  exact through_project kl p (sub hB)


end SharpSeries
