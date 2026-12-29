import LaminarPart

/-! The voter counts of the subelections before adding the last singleton leaves. -/

noncomputable section
namespace LaminarConsistency
open Finset
open scoped Classical

def startPart (s : Bool) (K : Finset (Fin 19)) (u v : ℕ) : Ballot → ℕ :=
  unitRow (.core s) u + rowsOf K (.outer s) v

def leftPart (s t : Bool) (L : Finset (Fin 11)) (K : Finset (Fin 19)) : Ballot → ℕ :=
  rowsOf L (.linked s t) 216 + rowsOf K (.outer s) 189

def rightPart (s t : Bool) (L : Finset (Fin 11)) (K : Finset (Fin 19)) : Ballot → ℕ :=
  (unitRow (.core s) 378 + rowsOf L (.linked s t) 378) + rowsOf K (.outer s) 315

def ground (s : Bool) (K : Finset (Fin 19)) : Finset Candidate :=
  block s ∪ (pair s ∪ K.image Candidate.outer)

def occupied (s : Bool) (L : Finset (Fin 11)) (K : Finset (Fin 19)) : Finset Candidate :=
  ground s K ∪ L.image Candidate.small

def chosen (s a b : Bool) : Bool := !(if s then b else a)

def designated (i : Fin 5) : Fin 19 := ⟨i.val, by omega⟩

theorem blockSize (s : Bool) : (block s).card = 16 := by
  unfold block
  rw [card_image_of_injective _ (show Function.Injective (Candidate.block s) from
    fun _ _ h => (Candidate.block.inj h).2)]
  simp

theorem pairSize (s : Bool) : (pair s).card = 2 := by
  unfold pair
  rw [card_image_of_injective _ (show Function.Injective (Candidate.pair s) from
    fun _ _ h => (Candidate.pair.inj h).2)]
  simp

theorem rowsOf_pos {I : Type} {T : Finset I} {v : I → Ballot} {n : ℕ} {b : Ballot}
    (h : 0 < rowsOf T v n b) : ∃ i ∈ T, b = v i := by
  by_contra he
  have heq : rowsOf T v n b = 0 := by
    simp only [rowsOf, Finset.sum_apply]
    exact sum_eq_zero fun i hi => ite_eq_right (fun h => he ⟨i,hi,h⟩)
  omega

theorem Part.enlarge {A : Ballot → Finset Candidate} {p : Ballot → ℕ} {k n : ℕ}
    {D E : Finset Candidate} (h : Part A p k n D) (he : D ⊆ E) : Part A p k n E :=
  ⟨h.feasible, h.voters, h.inside.trans he, h.used⟩

end LaminarConsistency
end
