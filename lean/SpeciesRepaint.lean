import SpeciesColour

/-!
# Local recolouring

A row may be altered on an index set if the new colouring respects its
internal blocks and the old colours remain at every exposed endpoint.
-/

namespace NormalDiagram

open DiagramInner

variable {X : Type}

def LocalRow (D : Diagram X) (A : X → Prop) (c : Bool) (u : Palette X) : Prop :=
  ∀ i j, A i → A j → D.r (i,c) (j,c) → (u i ↔ u j)

def Safe (D : Diagram X) (A : X → Prop) (c : Bool) (u v : Palette X) : Prop :=
  LocalRow D A c v ∧ ∀ i, (¬ A i ∨ Exposed D A (i,c)) → (u i ↔ v i)

variable {P : Partition X} {D : Diagram X} {A : X → Prop}
  {u v u' v' : Palette X} {c : Bool}

theorem local_fit (h : Fits P u v) (c : Bool) :
    LocalRow (rows P) A c (side c u v) :=
  fun _ _ _ _ k => eq_bits.mp k u v h

theorem LocalRow.safe (h : LocalRow D A c u) : Safe D A c u u :=
  ⟨h,fun _ _ => Iff.rfl⟩

theorem repaint (h : Fits P u v) (hu : Safe (rows P) A false u u')
    (hv : Safe (rows P) A true v v') : Fits P u' v' := by
  have safe (c : Bool) : Safe (rows P) A c (side c u v) (side c u' v') := by
    cases c
    · exact hu
    · exact hv
  have ev (i j : X) (c d : Bool) (k : (rows P).r (i,c) (j,d))
      (f : ¬ (A i ∧ A j ∧ c = d)) : side c u v i ↔ side c u' v' i := by
    apply (safe c).2 i
    by_cases hi : A i
    · right
      by_cases hj : A j
      · left
        intro b
        by_cases hb : b = c
        · subst b
          exact ⟨i,trivial,(rows P).iseqv.refl _⟩
        · have hn : c ≠ d := fun e => f ⟨hi,hj,e⟩
          have e : b = d := by cases b <;> cases c <;> cases d <;> first | rfl | contradiction
          subst b
          exact ⟨j,trivial,k⟩
      · exact Or.inr ⟨(j,d),k,hj⟩
    · exact Or.inl hi
  apply fits_of_bits
  intro i j c d k
  by_cases t : A i ∧ A j ∧ c = d
  · obtain ⟨a,b,rfl⟩ := t
    exact (safe c).1 i j a b k
  · have y := ev j i d c ((rows P).iseqv.symm k) (fun ⟨b,a,e⟩ => t ⟨a,b,e.symm⟩)
    exact (ev i j c d k t).symm.trans ((eq_bits.mp k u v h).trans y)

theorem both_constant (h : Connected D A) (a : LocalRow D A c v)
    (b : LocalRow D A (!c) v) (i j : X) (hi : A i) (hj : A j) : v i ↔ v j := by
  apply h (fun x => v i ↔ v x) _ i j hi hj Iff.rfl
  rintro p q hp hq ⟨d,k⟩ t
  apply t.trans
  by_cases hd : d = c
  · subst d
    exact a _ _ hp hq k
  · have e : d = !c := by cases c <;> cases d <;> first | rfl | contradiction
    subst d
    exact b _ _ hp hq k

/-- A connected failure of normality, with one distinguished label for each row. -/
structure Bad (D : Diagram X) (A : X → Prop) (f : Bool → X) : Prop where
  large : Large A
  conn : Connected D A
  inside : ∀ c, A (f c)
  cover : ∀ c i, A i → Exposed D A (i,c) → D.r (i,c) (f c,c)

theorem exists_bad (h : ¬ Normal D) : ∃ A f, Bad D A f := by
  by_contra no
  apply h
  rw [exposed_normal]
  intro B l hc
  by_contra hn
  have ll := l
  obtain ⟨x,_,ax,_,_⟩ := ll
  have e (c : Bool) : ∃ z, B z ∧ ∀ y, B y → Exposed D B (y,c) → D.r (y,c) (z,c) := by
    by_cases k : ∃ y, B y ∧ Exposed D B (y,c)
    · obtain ⟨z,hz,hk⟩ := k
      exact ⟨z,hz,fun y hy ey => Classical.byContradiction fun t =>
        hn ⟨c,y,z,hy,hz,ey,hk,t⟩⟩
    · exact ⟨x,ax,fun y hy ey => (k ⟨y,hy,ey⟩).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice e
  exact no ⟨B,f,l,hc,fun c => (hf c).1,fun c => (hf c).2⟩

end NormalDiagram
