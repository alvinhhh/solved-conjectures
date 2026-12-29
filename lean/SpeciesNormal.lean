import Mathlib.Order.Setoid.Basic

/-!
# Normal partitions as bipartite graphs

An index labels an edge between the blocks containing its upper and lower
copies. A marked vertex is a row block belonging to a transversal.
-/

namespace NormalDiagram

abbrev Diagram (X : Type) := Setoid (X × Bool)

variable {X : Type} (P : Diagram X)

/-- The block of p in the induced subpartition meets both rows. -/
def Through (A : X → Prop) (p : X × Bool) : Prop :=
  ∀ c : Bool, ∃ x, A x ∧ P.r p (x,c)

/-- The block of p is shortened on restriction to A. -/
def Shorter (A : X → Prop) (p : X × Bool) : Prop :=
  ∃ q, P.r p q ∧ ¬ A q.1

def Adj (x y : X) : Prop := ∃ c : Bool, P.r (x,c) (y,c)

def Large (A : X → Prop) : Prop := ∃ x y, A x ∧ A y ∧ x ≠ y

/-- Connectivity by common endpoints within the selected edges. -/
def Connected (A : X → Prop) : Prop :=
  ∀ U : X → Prop, (∀ x y, A x → A y → Adj P x y → U x → U y) →
    ∀ x y, A x → A y → U x → U y

/-- Two distinct row blocks on the same side satisfying Q. -/
def Two (A : X → Prop) (Q : X × Bool → Prop) : Prop :=
  ∃ (c : Bool) (x y : X), A x ∧ A y ∧ Q (x,c) ∧ Q (y,c) ∧ ¬ P.r (x,c) (y,c)

/-- The two clauses of Definition 5.3 on one index subset. -/
def Clauses (A : X → Prop) : Prop :=
  ((∀ p, ¬ Through P A p) → Two P A (Shorter P A)) ∧
  (∀ p, Through P A p → (∀ q, Through P A q → P.r p q) →
    ∃ q : X × Bool, A q.1 ∧ ¬ P.r p q ∧ Shorter P A q)

def Normal : Prop := ∀ A, Large A → Connected P A → Clauses P A

def Marked (p : X × Bool) : Prop := Through P (fun _ => True) p

def Exposed (A : X → Prop) (p : X × Bool) : Prop :=
  Marked P p ∨ Shorter P A p

variable {P} {A : X → Prop} {p q : X × Bool}

theorem Through.move (hp : Through P A p) (h : P.r p q) : Through P A q := by
  intro c
  obtain ⟨i,hi,he⟩ := hp c
  exact ⟨i,hi,P.iseqv.trans (P.iseqv.symm h) he⟩

theorem Through.marked (hp : Through P A p) : Marked P p := by
  intro c
  obtain ⟨x,_,he⟩ := hp c
  exact ⟨x,trivial,he⟩

theorem exposed_iff : Exposed P A p ↔ Through P A p ∨ Shorter P A p := by
  constructor
  · rintro (hp|hp)
    · by_cases hs : Shorter P A p
      · exact Or.inr hs
      left
      intro c
      obtain ⟨x,_,he⟩ := hp c
      exact ⟨x,Classical.byContradiction (fun h => hs ⟨(x,c),he,h⟩),he⟩
    · exact Or.inr hp
  · exact Or.imp Through.marked id

theorem clauses_iff : Clauses P A ↔ Two P A (Exposed P A) := by
  constructor
  · intro h
    by_cases hex : ∃ p, Through P A p
    · obtain ⟨p,hp⟩ := hex
      by_cases hu : ∀ q, Through P A q → P.r p q
      · obtain ⟨⟨y,c⟩,hy,hne,hs⟩ := h.2 p hp hu
        obtain ⟨x,hx,hx'⟩ := hp c
        exact ⟨c,x,y,hx,hy,Or.inl (hp.move hx').marked,Or.inr hs,
          fun e => hne (P.iseqv.trans hx' e)⟩
      · obtain ⟨q,hq,hne⟩ : ∃ q, Through P A q ∧ ¬ P.r p q := by
          by_contra hn
          exact hu fun q hq => Classical.byContradiction fun e => hn ⟨q,hq,e⟩
        obtain ⟨x,hx,hx'⟩ := hp false
        obtain ⟨y,hy,hy'⟩ := hq false
        exact ⟨false,x,y,hx,hy,Or.inl (hp.move hx').marked,Or.inl (hq.move hy').marked,
          fun e => hne (P.iseqv.trans (P.iseqv.trans hx' e) (P.iseqv.symm hy'))⟩
    · obtain ⟨c,x,y,hx,hy,ux,uy,hne⟩ := h.1 (fun p hp => hex ⟨p,hp⟩)
      exact ⟨c,x,y,hx,hy,Or.inr ux,Or.inr uy,hne⟩
  · rintro ⟨c,x,y,hx,hy,ux,uy,hne⟩
    have lx := exposed_iff.mp ux
    have ly := exposed_iff.mp uy
    refine ⟨fun h => ⟨c,x,y,hx,hy,lx.resolve_left (h _),ly.resolve_left (h _),hne⟩,?_⟩
    intro p _ hu
    by_cases ex : P.r p (x,c)
    · have ey : ¬ P.r p (y,c) := fun k => hne (P.iseqv.trans (P.iseqv.symm ex) k)
      exact ⟨(y,c),hy,ey,ly.resolve_left (fun h => ey (hu _ h))⟩
    · exact ⟨(x,c),hx,ex,lx.resolve_left (fun h => ex (hu _ h))⟩

theorem exposed_normal (P : Diagram X) :
    Normal P ↔ ∀ A, Large A → Connected P A → Two P A (Exposed P A) :=
  ⟨fun h A g k => clauses_iff.mp (h A g k),fun h A g k => clauses_iff.mpr (h A g k)⟩

/-- Remove adjacency through at most one chosen vertex on each side. -/
def Step (P : Diagram X) (f : Bool → X) (x y : X) : Prop :=
  ∃ c : Bool, P.r (x,c) (y,c) ∧ ¬ P.r (x,c) (f c,c)

def Reach (step : X → X → Prop) (x y : X) : Prop :=
  ∀ U : X → Prop, (∀ i j, step i j → U i → U j) → U x → U y

/-- Keep precisely the components avoiding the other marked vertices. -/
def Keep (P : Diagram X) (f : Bool → X) (x : X) : Prop :=
  ∀ y, Reach (Step P f) x y → ∀ c, Marked P (y,c) → P.r (y,c) (f c,c)

def Test (P : Diagram X) : Prop :=
  ∀ (f : Bool → X) x y, Keep P f x → Keep P f y → Adj P x y → x = y

private theorem keep_step {f : Bool → X} {x y : X}
    (hx : Keep P f x) (h : Step P f x y) : Keep P f y :=
  fun z hz => hx z fun U k hu => hz U k (k x y h hu)

private theorem cover {c : Bool} {x : X}
    (_hx : A x) (h : ¬ Two P A (Exposed P A)) :
    ∃ z, ∀ y, A y → Exposed P A (y,c) → P.r (y,c) (z,c) := by
  by_cases he : ∃ y, A y ∧ Exposed P A (y,c)
  · obtain ⟨z,hz,he⟩ := he
    exact ⟨z,fun y hy ey => Classical.byContradiction fun k =>
      h ⟨c,y,z,hy,hz,ey,he,k⟩⟩
  · exact ⟨x,fun y hy ey => (he ⟨y,hy,ey⟩).elim⟩

private theorem normal_of_test (h : Test P) : Normal P := by
  rw [exposed_normal]
  intro A hl hc
  obtain ⟨x,y,hx,hy,hne⟩ := hl
  by_contra hn
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun c => cover (P := P) (c := c) hx hn)
  have sub : ∀ i, A i → Keep P f i := by
    intro i hi j hj
    have hj' : A j := by
      refine hj A ?_ hi
      rintro a b ⟨c,hc',hne'⟩ ha
      by_contra hb
      exact hne' (hf c a ha (Or.inr ⟨(b,c),hc',hb⟩))
    exact fun c hm => hf c j hj' (Or.inl hm)
  apply hne
  apply hc (fun i => x = i) _ x y hx hy rfl
  exact fun i j hi hj ed e => e.trans (h f i j (sub i hi) (sub j hj) ed)

private theorem test_of_normal (h : Normal P) : Test P := by
  intro f x y hx hy he
  by_contra hne
  let step := fun i j => Adj P i j ∧ Keep P f j
  let A := Reach step x
  have ax : A x := fun _ _ k => k
  have push : ∀ i j, A i → step i j → A j :=
    fun i j hi k U hk u => hk i j k (hi U hk u)
  have good : ∀ i, A i → Keep P f i := fun i hi => hi _ (fun _ _ k _ => k.2) hx
  have ay := push x y ax ⟨he,hy⟩
  have conn : Connected P A := by
    intro U hu i j hi hj ui
    have ux : U x := by
      apply Classical.byContradiction
      intro hnx
      have hni := hi (fun k => A k ∧ ¬ U k) (by
        rintro a b ⟨⟨c,k⟩,hb⟩ ⟨ha,hna⟩
        have ab := push a b ha ⟨⟨c,k⟩,hb⟩
        exact ⟨ab,fun ub => hna (hu b a ab ha ⟨c,P.iseqv.symm k⟩ ub)⟩) ⟨ax,hnx⟩
      exact hni.2 ui
    exact (hj (fun k => A k ∧ U k) (by
      intro a b k ha
      have hb := push a b ha.1 k
      exact ⟨hb,hu a b ha.1 hb k.1 ha.2⟩) ⟨ax,ux⟩).2
  have exp : ∀ i c, A i → Exposed P A (i,c) → P.r (i,c) (f c,c) := by
    rintro i c ai (hm|⟨⟨j,b⟩,k,hnj⟩)
    · exact good i ai i (fun _ _ k => k) c hm
    · by_cases hcb : c = b
      · subst b
        by_contra hbad
        exact hnj (push i j ai ⟨⟨c,k⟩,keep_step (good i ai) ⟨c,k,hbad⟩⟩)
      · have hm : Marked P (i,c) := by
          intro d
          by_cases hdc : d = c
          · subst d
            exact ⟨i,trivial,P.iseqv.refl _⟩
          · have hdb : d = b := by cases c <;> cases b <;> cases d <;> first | rfl | contradiction
            subst d
            exact ⟨j,trivial,k⟩
        exact good i ai i (fun _ _ l => l) c hm
  obtain ⟨c,i,j,hi,hj,ei,ej,hij⟩ := (exposed_normal P).mp h A ⟨x,y,ax,ay,hne⟩ conn
  exact hij (P.iseqv.trans (exp i c hi ei) (P.iseqv.symm (exp j c hj ej)))

theorem cut_test (P : Diagram X) : Normal P ↔ Test P :=
  ⟨test_of_normal,normal_of_test⟩

end NormalDiagram
