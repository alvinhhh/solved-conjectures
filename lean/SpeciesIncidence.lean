import SpeciesNormal

/-!
# Edge-labelled bipartite graphs with a partial matching of the vertices

The vertices on either side are the nonempty classes of the corresponding
equivalence relation on the edges. Two fibre laws express the matching
property without choices of vertex names.
-/

namespace NormalDiagram

structure Incidence (X : Type) where
  side : Bool → Setoid X
  link : X → X → Prop
  left : ∀ i j, link i j → ∀ k, link k j ↔ (side false).r k i
  right : ∀ i j, link i j → ∀ k, link i k ↔ (side true).r k j

variable {X : Type}

def graph (P : Diagram X) : Incidence X where
  side c := Setoid.comap (fun x => (x,c)) P
  link i j := P.r (i,false) (j,true)
  left _ _ h _ := ⟨fun k => P.iseqv.trans k (P.iseqv.symm h), fun k => P.iseqv.trans k h⟩
  right _ _ h _ := ⟨fun k => P.iseqv.trans (P.iseqv.symm k) h,
    fun k => P.iseqv.trans h (P.iseqv.symm k)⟩

namespace Incidence

variable (G : Incidence X)

def joined : X × Bool → X × Bool → Prop
  | (i,false), (j,false) => (G.side false).r i j
  | (i,true), (j,true) => (G.side true).r i j
  | (i,false), (j,true) => G.link i j
  | (i,true), (j,false) => G.link j i

theorem equiv_joined : Equivalence G.joined := by
  constructor
  · rintro ⟨x,c⟩
    cases c <;> exact (G.side _).iseqv.refl x
  · rintro ⟨x,c⟩ ⟨y,d⟩ h
    cases c <;> cases d
    · exact (G.side false).iseqv.symm h
    · exact h
    · exact h
    · exact (G.side true).iseqv.symm h
  · rintro ⟨x,c⟩ ⟨y,d⟩ ⟨z,e⟩ h k
    cases c <;> cases d <;> cases e
    · exact (G.side false).iseqv.trans h k
    · exact (G.left y z k x).mpr h
    · exact (G.left z y k x).mp h
    · exact (G.right x y h z).mpr ((G.side true).iseqv.symm k)
    · exact (G.left y x h z).mpr ((G.side false).iseqv.symm k)
    · exact (G.right y z k x).mp h
    · exact (G.right z y k x).mpr h
    · exact (G.side true).iseqv.trans h k

@[instance_reducible] def decode : Diagram X := ⟨G.joined,G.equiv_joined⟩

theorem paired (i : X) (c : Bool) :
    Marked G.decode (i,c) ↔ ∃ j, if c then G.link j i else G.link i j := by
  cases c
  · constructor
    · intro h
      obtain ⟨j,_,k⟩ := h true
      exact ⟨j,k⟩
    · rintro ⟨j,k⟩ (_|_)
      · exact ⟨i,trivial,G.decode.iseqv.refl _⟩
      · exact ⟨j,trivial,k⟩
  · constructor
    · intro h
      obtain ⟨j,_,k⟩ := h false
      exact ⟨j,k⟩
    · rintro ⟨j,k⟩ (_|_)
      · exact ⟨j,trivial,k⟩
      · exact ⟨i,trivial,G.decode.iseqv.refl _⟩

theorem same_side (x y : X) (c : Bool) : G.decode.r (x,c) (y,c) ↔ (G.side c).r x y := by
  cases c <;> rfl

theorem graph_decode : graph G.decode = G := by
  have h : (graph G.decode).side = G.side := by
    funext c
    exact Setoid.ext fun x y => G.same_side x y c
  have k : (graph G.decode).link = G.link := rfl
  generalize graph G.decode = H at *
  cases H
  cases G
  cases h
  cases k
  rfl

def step (f : Bool → X) (i j : X) : Prop :=
  ∃ c, (G.side c).r i j ∧ ¬ (G.side c).r i (f c)

def allowed (f : Bool → X) (i : X) : Prop :=
  ∀ j, Reach (G.step f) i j → ∀ c,
    (∃ k, if c then G.link k j else G.link j k) → (G.side c).r j (f c)

/-- A test entirely in terms of incidence and the matching. -/
def admissible : Prop :=
  ∀ (f : Bool → X) i j, G.allowed f i → G.allowed f j →
    (∃ c, (G.side c).r i j) → i = j

theorem normal_iff : Normal G.decode ↔ G.admissible := by
  have hs : ∀ f, Step G.decode f = G.step f := by
    intro f
    funext i j
    simp only [Step,step,same_side]
  have hk : ∀ f, Keep G.decode f = G.allowed f := by
    intro f
    funext i
    simp only [Keep,allowed,hs,paired,same_side]
  simp only [cut_test,Test,admissible,hk,Adj,same_side]

/-- Distinct edges cannot have the same two endpoints. -/
theorem simple (h : G.admissible) {i j : X} (he : ∀ c, (G.side c).r i j) : i = j := by
  let f := fun _ : Bool => j
  have a : ∀ x, (∀ c, (G.side c).r x j) → G.allowed f x := by
    intro x hx y hy c _
    have e : x = y := by
      apply hy (fun z => x = z) _ rfl
      rintro z w ⟨d,_,hn⟩ rfl
      exact (hn (hx d)).elim
    subst y
    exact hx c
  exact h f i j (a i he) (a j fun c => (G.side c).iseqv.refl j) ⟨false,he false⟩

end Incidence

theorem decode_graph (P : Diagram X) : (graph P).decode = P := by
  apply Setoid.ext
  rintro ⟨i,c⟩ ⟨j,d⟩
  cases c <;> cases d
  · rfl
  · rfl
  · exact ⟨P.iseqv.symm,P.iseqv.symm⟩
  · rfl

def incidenceEquiv (X : Type) : Diagram X ≃ Incidence X :=
  ⟨graph, Incidence.decode, decode_graph, Incidence.graph_decode⟩

abbrev Form (X : Type) := {P : Diagram X // Normal P}

abbrev Network (X : Type) := {G : Incidence X // G.admissible}

def presentation (X : Type) : Form X ≃ Network X where
  toFun P := ⟨graph P.val, (graph P.val).normal_iff.mp (by rw [decode_graph]; exact P.property)⟩
  invFun G := ⟨G.val.decode, G.val.normal_iff.mpr G.property⟩
  left_inv P := Subtype.ext (decode_graph P.val)
  right_inv G := Subtype.ext G.val.graph_decode

end NormalDiagram
