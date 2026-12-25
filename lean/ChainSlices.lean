import InnerDefs

/-! Rank-one fragments of partial transformations. Products are in application order. -/
namespace ChainSlices
open InnerMatrix

/-- A faithful realization by partial transformations, closed under restriction
to individual nonempty fibres. No closure under arbitrary unions is assumed. -/
structure Family (S X : Type) [Monoid S] where
  edge : S → X → X → Prop
  ext : ∀ {a b}, (∀ i j, edge a i j ↔ edge b i j) → a = b
  single : ∀ {a i j k}, edge a i j → edge a i k → j = k
  product : ∀ a b i k, edge (a*b) i k ↔ ∃ j, edge a i j ∧ edge b j k
  slice : ∀ {a i j}, edge a i j → ∃ u, ∀ r t, edge u r t ↔ edge a r t ∧ t = j

variable {S X : Type} [Monoid S] (M : Family S X)

/-- A whole nonempty fibre, regarded as a constant partial transformation. -/
def Part (a u : S) : Prop :=
  ∃ i j, M.edge a i j ∧ ∀ r t, M.edge u r t ↔ M.edge a r t ∧ t = j

def OneValue (u : S) : Prop :=
  (∃ i j, M.edge u i j) ∧
  ∀ i j k l, M.edge u i j → M.edge u k l → j = l

theorem part_iff (a u : S) :
    Part M a u ↔ OneValue M u ∧
    ∀ i j, M.edge u i j → ∀ k, M.edge u k j ↔ M.edge a k j := by
  constructor
  · rintro ⟨r,s,ha,h⟩
    refine ⟨⟨⟨r,s,(h _ _).2 ⟨ha,rfl⟩⟩,?_⟩,?_⟩
    · intro i j k l a b
      exact ((h _ _).mp a).2.trans ((h _ _).mp b).2.symm
    · intro i j hu k
      exact (h k j).trans (and_iff_left ((h i j).mp hu).2)
  · rintro ⟨⟨⟨i,j,h⟩,h1⟩,h2⟩
    refine ⟨i,j,(h2 _ _ h i).mp h,?_⟩
    intro r t
    constructor
    · intro he
      exact ⟨(h2 _ _ he r).mp he,h1 _ _ _ _ he h⟩
    · rintro ⟨h',rfl⟩
      exact (h2 _ _ h r).mpr h'

theorem covered (a : S) (i j : X) : M.edge a i j ↔ ∃ u, Part M a u ∧ M.edge u i j := by
  constructor
  · intro e
    obtain ⟨u,h⟩ := M.slice e
    exact ⟨u,⟨i,j,e,h⟩,(h _ _).mpr ⟨e,rfl⟩⟩
  · rintro ⟨u,⟨_,_,_,h⟩,e⟩
    exact ((h _ _).mp e).1

theorem part_ext {a b : S} (h : ∀ u, Part M a u ↔ Part M b u) : a = b := by
  apply M.ext
  intro i j
  rw [covered M a,covered M b]
  exact exists_congr (fun u => and_congr_left' (h u))

/-- The domain test is left and right absorption. -/
def Fixes (s a : S) : Prop := s*a = a ∧ a*s = a

theorem fixes_iff (s a : S) :
    Fixes s a ↔ ∀ i j, M.edge a i j ↔
      (∃ k, M.edge s i k ∧ M.edge a k j) ∧ M.edge s j j := by
  constructor
  · rintro ⟨hl,hr⟩ i j
    have e := M.product s a i j
    rw [hl] at e
    refine ⟨fun h => ⟨e.mp h,?_⟩,fun h => e.mpr h.1⟩
    have d := M.product a s i j
    rw [hr] at d
    obtain ⟨k,hk,he⟩ := d.mp h
    exact M.single hk h ▸ he
  · intro h
    constructor
    · apply M.ext
      intro i j
      rw [M.product]
      constructor
      · rintro ⟨k,u,v⟩
        exact (h _ _).mpr ⟨⟨k,u,v⟩,((h _ _).mp v).2⟩
      · exact fun e => ((h i j).mp e).1
    · apply M.ext
      intro i j
      rw [M.product]
      constructor
      · rintro ⟨k,u,v⟩
        exact M.single ((h _ _).mp u).2 v ▸ u
      · exact fun e => ⟨j,e,((h _ _).mp e).2⟩

theorem fixes_parts (s a : S) :
    Fixes s a ↔ ∀ u, Part M a u → Fixes s u := by
  constructor
  · intro ha u hu
    obtain ⟨r,t,_,e⟩ := hu
    apply (fixes_iff M s u).mpr
    intro i j
    constructor
    · intro hf
      obtain ⟨v,hj⟩ := (e _ _).mp hf
      obtain ⟨⟨k,hs,hk⟩,hl⟩ := ((fixes_iff M s a).mp ha _ _).mp v
      exact ⟨⟨k,hs,(e _ _).mpr ⟨hk,hj⟩⟩,hl⟩
    · rintro ⟨⟨k,b,c⟩,d⟩
      obtain ⟨v,hj⟩ := (e _ _).mp c
      exact (e _ _).mpr ⟨((fixes_iff M s a).mp ha _ _).mpr ⟨⟨k,b,v⟩,d⟩,hj⟩
  · intro h
    apply (fixes_iff M s a).mpr
    intro i j
    constructor
    · intro he
      obtain ⟨u,p,f⟩ := (covered M a i j).mp he
      obtain ⟨⟨k,b,c⟩,d⟩ := ((fixes_iff M s u).mp (h u p) _ _).mp f
      exact ⟨⟨k,b,(covered M a _ _).mpr ⟨u,p,c⟩⟩,d⟩
    · rintro ⟨⟨k,b,c⟩,d⟩
      obtain ⟨u,p,f⟩ := (covered M a k j).mp c
      exact (covered M a _ _).mpr ⟨u,p,((fixes_iff M s u).mp (h u p) _ _).mpr
        ⟨⟨k,b,f⟩,d⟩⟩

end ChainSlices

#print axioms ChainSlices.Family
#print axioms ChainSlices.Part
#print axioms ChainSlices.OneValue
#print axioms ChainSlices.part_iff
#print axioms ChainSlices.covered
#print axioms ChainSlices.part_ext
#print axioms ChainSlices.Fixes
#print axioms ChainSlices.fixes_iff
#print axioms ChainSlices.fixes_parts
