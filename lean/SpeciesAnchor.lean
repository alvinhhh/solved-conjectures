import SpeciesColour

/-!
# Two-sided idempotent stabilizers of normal partitions

An unmarked block of a stabilizer persists unchanged. In one component of
its row equivalences, each side has at most one marked block. These facts
force all its same-row classes to be singletons at a normal form.
-/

namespace NormalDiagram

open DiagramInner

variable {X : Type} {P E : Partition X}

def Separate (T : Partition X) : Prop :=
  ∀ i j c, (rows T).r (i,c) (j,c) → i = j

theorem side_inclusion (l : E * P = P) (r : P * E = P) (i j : X) (c : Bool)
    (h : (rows E).r (i,c) (j,c)) : (rows P).r (i,c) (j,c) := by
  apply eq_bits.mpr
  intro u v huv
  cases c
  · obtain ⟨w,k,_⟩ := fits_mul.mp (show Fits (E * P) u v by rwa [l])
    exact eq_bits.mp h u w k
  · obtain ⟨w,_,k⟩ := fits_mul.mp (show Fits (P * E) u v by rwa [r])
    exact eq_bits.mp h w v k

private theorem unmarked_stays (l : E * P = P) (r : P * E = P) {p : X × Bool}
    (hn : ¬ Marked (rows E) p) (q : X × Bool) (h : (rows P).r p q) :
    (rows E).r p q := by
  let u : Palette X := fun x => (rows E).r p (x,false)
  let v : Palette X := fun x => (rows E).r p (x,true)
  have he : Fits E u v := by
    apply fits_of_bits
    have ev (c : Bool) (x : X) : side c u v x = (rows E).r p (x,c) := by
      cases c <;> rfl
    intro i j c d k
    rw [ev,ev]
    exact ⟨fun a => (rows E).iseqv.trans a k,
      fun b => (rows E).iseqv.trans b ((rows E).iseqv.symm k)⟩
  have alt : u = blank ∨ v = blank := by
    by_cases hx : ∃ x, u x
    · obtain ⟨x,hx⟩ := hx
      right
      funext y
      apply propext
      exact ⟨fun hy => hn (by
        rintro (_|_)
        · exact ⟨x,trivial,hx⟩
        · exact ⟨y,trivial,hy⟩),False.elim⟩
    · left
      funext y
      exact propext ⟨fun hy => hx ⟨y,hy⟩,False.elim⟩
  have hp : Fits P u v := by
    rcases alt with a|a
    · have h0 : Fits P u u := by rw [a]; exact fits_blank P
      exact r ▸ (show Fits (P * E) u v from ⟨u,h0,he⟩)
    · have h0 : Fits P v v := by rw [a]; exact fits_blank P
      exact l ▸ (show Fits (E * P) u v from ⟨v,he,h0⟩)
  have ev (z : X × Bool) : side z.2 u v z.1 = (rows E).r p z := by
    rcases z with ⟨z,c⟩
    cases c <;> rfl
  have k := (eq_bits (P := P) (i := p.1) (j := q.1) (c := p.2) (d := q.2)).mp h u v hp
  rw [ev,ev] at k
  exact k.mp ((rows E).iseqv.refl p)

private theorem unmarked_same_side (D : Diagram X) {i j : X} {c d : Bool}
    (hn : ¬ Marked D (i,c)) (h : D.r (i,c) (j,d)) : c = d := by
  by_contra hne
  apply hn
  intro a
  by_cases ha : a = c
  · subst a
    exact ⟨i,trivial,D.iseqv.refl _⟩
  · have e : a = d := by cases a <;> cases c <;> cases d <;> first | rfl | contradiction
    subst a
    exact ⟨j,trivial,h⟩

private theorem marked_bits {u v w : Palette X} (h : Fits E u v)
    (a : Fits E u w) (b : Fits E w v) {i : X} {c : Bool}
    (hm : Marked (rows E) (i,c)) : side c u v i ↔ w i := by
  cases c
  · obtain ⟨j,_,he⟩ := hm true
    exact (eq_bits.mp he _ _ h).trans (eq_bits.mp he _ _ b).symm
  · obtain ⟨j,_,he⟩ := hm false
    exact (eq_bits.mp he _ _ h).trans (eq_bits.mp he _ _ a).symm

private theorem middle {u v w : Palette X} (a : Fits E u w) (b : Fits E w v)
    {i j : X} (h : Reach (Adj (rows E)) i j) : w i ↔ w j := by
  apply h (fun k => w i ↔ w k) _ Iff.rfl
  rintro x y ⟨(_|_),e⟩ hx
  · exact hx.trans (eq_bits.mp e _ _ b)
  · exact hx.trans (eq_bits.mp e _ _ a)

private theorem reach_component (l : E * P = P) (r : P * E = P) (x : X) :
    Connected (rows P) (Reach (Adj (rows E)) x) := by
  let A := Reach (Adj (rows E)) x
  have ax : A x := fun _ _ k => k
  have next : ∀ i j, Adj (rows E) i j → A i → A j :=
    fun i j k hi U h u => h i j k (hi U h u)
  have inc : ∀ i j, Adj (rows E) i j → Adj (rows P) i j := by
    rintro i j ⟨c,e⟩
    exact ⟨c,side_inclusion l r i j c e⟩
  intro U hu i j hi hj ui
  have ux : U x := by
    by_contra hn
    apply (hi (fun z => A z ∧ ¬ U z) _ ⟨ax,hn⟩).2 ui
    rintro p q ⟨c,e⟩ ⟨hp,hnp⟩
    have hq := next p q ⟨c,e⟩ hp
    exact ⟨hq,fun uq => hnp (hu q p hq hp (inc q p ⟨c,(rows E).iseqv.symm e⟩) uq)⟩
  exact (hj (fun z => A z ∧ U z) (by
    intro p q e hp
    have hq := next p q e hp.1
    exact ⟨hq,hu p q hp.1 hq (inc p q e) hp.2⟩) ⟨ax,ux⟩).2

theorem separate_of_normal (hn : Normal (rows P)) (l : E * P = P) (r : P * E = P)
    (he : E * E = E) : Separate E := by
  intro x y c hxy
  by_contra hne
  let A := Reach (Adj (rows E)) x
  have ax : A x := fun _ _ k => k
  have ay : A y := fun _ h k => h _ _ ⟨c,hxy⟩ k
  have hm : ∀ i d, A i → Exposed (rows P) A (i,d) → Marked (rows E) (i,d) := by
    intro i d ai hi
    by_contra hu
    rcases hi with hi|⟨⟨j,f⟩,hj,nj⟩
    · apply hu
      intro e
      obtain ⟨j,_,hj⟩ := hi e
      exact ⟨j,trivial,unmarked_stays l r hu _ hj⟩
    · have t := unmarked_stays l r hu _ hj
      have de := unmarked_same_side _ hu t
      subst f
      exact nj (fun U h k => h i j ⟨d,t⟩ (ai U h k))
  obtain ⟨d,i,j,ai,aj,ei,ej,nij⟩ := (exposed_normal _).mp hn A
    ⟨x,y,ax,ay,hne⟩ (reach_component l r x)
  apply nij
  apply side_inclusion l r
  apply eq_bits.mpr
  intro u v huv
  obtain ⟨w,a,b⟩ := fits_mul.mp (show Fits (E * E) u v by rwa [he])
  exact (marked_bits huv a b (hm _ _ ai ei)).trans (((middle a b ai).symm.trans
    (middle a b aj)).trans (marked_bits huv a b (hm _ _ aj ej)).symm)

end NormalDiagram
