import Mathlib.Combinatorics.SimpleGraph.Basic

namespace Spider

variable {S : Type} {A : S → Type} (d : ∀ s, A s → ℕ)

/-- Arm positions start at zero, one edge away from the stem. -/
abbrev ArmVertex := S ⊕ Σ s, Σ a, Fin (d s a)

abbrev stemV (s : S) : ArmVertex d := Sum.inl s
abbrev armV (s : S) (a : A s) (i : Fin (d s a)) : ArmVertex d := Sum.inr ⟨s, a, i⟩

variable (H : SimpleGraph S)

/-- The four possible edge orientations in the graph obtained by attaching arms. -/
inductive ArmAdj : ArmVertex d → ArmVertex d → Prop
  | stem {s t : S} (h : H.Adj s t) : ArmAdj (stemV d s) (stemV d t)
  | attach {s : S} {a : A s} {i : Fin (d s a)} (h : i.val = 0) :
      ArmAdj (stemV d s) (armV d s a i)
  | detach {s : S} {a : A s} {i : Fin (d s a)} (h : i.val = 0) :
      ArmAdj (armV d s a i) (stemV d s)
  | step {s : S} {a : A s} {i j : Fin (d s a)}
      (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      ArmAdj (armV d s a i) (armV d s a j)

def armGraph : SimpleGraph (ArmVertex d) where
  Adj := ArmAdj d H
  symm := by
    constructor
    intro x y h
    cases h with
    | stem e => exact .stem e.symm
    | attach e => exact .detach e
    | detach e => exact .attach e
    | step e => exact .step e.symm
  loopless := by
    constructor
    intro x h
    cases h with
    | stem e => exact e.ne rfl
    | step e => omega

def ContainsStem (B : Set (ArmVertex d)) : Prop := ∀ s, stemV d s ∈ B

end Spider
