import LineReverse

namespace KuhnLine
variable {n p : ℕ}

theorem Box.start_enabled (f : Paint n p) : Node.enabled f (Box.start p).node := by
  refine ⟨Nat.zero_le n,0,1,?_⟩
  exact fun _ => @Subsingleton.elim (Fin 1) (by infer_instance) _ _

theorem Node.zero (v : Node p) : v.1 = 0 ↔ v = (Box.start p).node := by
  constructor
  · obtain ⟨d,b⟩ := v
    change d = 0 → _
    rintro rfl
    rw [b.unique_start]
    rfl
  · rintro rfl
    rfl

/-- All incidences have an inverse at the cell selected by the grid
rule. The node type also represents cells above the ambient dimension.
These are inactive. -/
def Paint.path (f : Paint n p) (hp : 0 < p) : Diagram (Node p) n where
  origin := (Box.start p).node
  active := Node.enabled f
  dim := Sigma.fst
  colors := fun v => v.2.labels f
  steps := fun v => v.2.steps
  cross := fun v => v.2.cross hp
  base := Box.start_enabled f
  zero := fun v _ => Node.zero v
  bound := fun _ h => h.1
  valid := fun _ h _ => h.2
  leaves := by
    intro e
    have bad : 1 = (0:ℕ) := congrArg Sigma.fst e
    exact Nat.one_ne_zero bad
  reciprocal := by
    intro v h s i a
    obtain ⟨b,j,hj,e⟩ := Box.reverse_all f hp v h.1 a
    exact ⟨Node.edge_enabled b hj,j,hj,e⟩

end KuhnLine

#print axioms KuhnLine.Box.start_enabled
#print axioms KuhnLine.Node.zero
#print axioms KuhnLine.Paint.path
