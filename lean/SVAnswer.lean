import SVEquiv
import SVWitness

namespace AssocTest

/-- Either outer associativity clause may be omitted, but omitting both is invalid. -/
theorem optimality :
    (∀ {X : Type} (q : Law X) (A : Set X), IsLoop q → Normal q A →
      (A3 q A ↔ C1 q A ∧ C2 q A ∧ C3 q A ∧ C6 q A) ∧
      (A3 q A ↔ C1 q A ∧ C2 q A ∧ C5 q A ∧ C6 q A)) ∧
    ∃ (q : Law (Bool × Fin 4)) (A : Set (Bool × Fin 4)),
      IsLoop q ∧ Normal q A ∧ C1 q A ∧ C2 q A ∧ C4 q A ∧ C6 q A ∧
      ¬ C3 q A ∧ ¬ C5 q A ∧ ¬ A3 q A := by
  refine ⟨?_,oct,core,?_⟩
  · intro X q A h _
    exact reduced h
  obtain ⟨l,n,i,ii,iv,vi,n3,n5⟩ := witness
  exact ⟨l,n,i,ii,iv,vi,n3,n5,fun h => n3 h.2.2.1⟩

end AssocTest

#print axioms AssocTest.optimality
