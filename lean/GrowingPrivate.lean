import GrowingService

/-! A site indispensable to the temporary panel has a private requirement. -/
noncomputable section
namespace MovingCenters.Incremental
open Finset
open scoped Classical

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {N C E G P Q T A : Finset X} {U V : Finset (Finset X)} {x z : X} {h b q k e i : ℕ}


variable {L : Layers X} {c : X} {r : ℝ}

structure Sole (B : Balls D M) (C : Finset X) (c : X) (G : Finset X) (r : ℝ) : Prop where
  near : D.d (B.site G) c ≤ r * B.radius G
  no : ¬ Within B (C.erase c) G r

theorem Sole.forces (s : Sole B C c G r) (hz : z ∈ C)
    (d : D.d (B.site G) z ≤ r * B.radius G) : z = c :=
  Classical.byContradiction fun ne => s.no ⟨z,mem_erase.mpr ⟨ne,hz⟩,d⟩

theorem sole (cov : Within B C G r) (lost : ¬ Within B (C.erase c) G r) :
    Sole B C c G r := by
  obtain ⟨z,hz,d⟩ := cov
  by_cases eq : z = c
  · exact ⟨eq ▸ d,lost⟩
  exact (lost ⟨z,mem_erase.mpr ⟨eq,hz⟩,d⟩).elim

def SmallBill (B : Balls D M) (N : Finset X) (h e : ℕ) (U : Finset (Finset X))
    (C : Finset X) (c : X) (G : Finset X) :=
  Light B N h e G ∧ ∃ P ∈ U, Proxy B G P ∧ Sole B C c P (77/5)

def MidBill (B : Balls D M) (L : Layers X) (e : ℕ) (C : Finset X) (c : X) (G : Finset X) :=
  Middle B L e G ∧ Sole B C c G 11

def Ticket (B : Balls D M) (N : Finset X) (h e : ℕ) (L : Layers X) (U : Finset (Finset X))
    (C : Finset X) (c : X) (G : Finset X) : Option ℕ → Prop
  | none => SmallBill B N h e U C c G ∨ MidBill B L e C c G
  | some i => G ∈ L (e+2+i) ∧ Sole B C c G 11

theorem Service.private_object (a : Service B N h e L U C)
    (fail : ¬ Service B N h e L U (C.erase c)) :
    ∃ G o, Ticket B N h e L U C c G o := by
  by_contra! no
  apply fail
  constructor
  · intro i hi T ht
    by_contra lost
    apply no T (some (i-(e+2)))
    exact ⟨by rwa [show e+2+(i-(e+2)) = i by omega],sole (a.large _ hi _ ht) lost⟩
  · intro T ht
    by_contra lost
    exact no T none (Or.inr ⟨ht,sole (a.middle T ht) lost⟩)
  · intro G hg
    obtain ⟨P,hp,px,w⟩ := a.small _ hg
    refine ⟨P,hp,px,?_⟩
    by_contra lost
    exact no G none (Or.inl ⟨hg,P,hp,px,sole w lost⟩)

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.Sole
#print axioms MovingCenters.Incremental.Sole.forces
#print axioms MovingCenters.Incremental.sole
#print axioms MovingCenters.Incremental.SmallBill
#print axioms MovingCenters.Incremental.MidBill
#print axioms MovingCenters.Incremental.Ticket
#print axioms MovingCenters.Incremental.Service.private_object
