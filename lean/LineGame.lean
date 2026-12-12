import LineHard

/-! Unary order followed by a row-major adjacency matrix. Bits in
row i specify edges out of i. Loops are allowed. -/
namespace ThresholdMarket.Wire
open KuhnLine Codec

abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool

def adjacency : Codec (Σ n, Matrix n) := count.dep fun n => (flag.vec n).vec n

variable {n : ℕ} (a : Matrix n)

def incoming (v : Fin n) := Finset.univ.filter fun u => a u v = true
def outgoing (u : Fin n) := Finset.univ.filter fun v => a u v = true

def admissible : Prop :=
  (∀ v, (incoming a v).card ≤ 2) ∧ (∀ u, (outgoing a u).card ≤ 2)

instance : Decidable (admissible a) := by unfold admissible; infer_instance

def game (h : admissible a) : Game (Fin n) where
  incoming := incoming a
  outgoing := outgoing a
  consistent _ _ := by simp [incoming,outgoing]
  indegree := h.1
  outdegree := h.2

abbrev Source := Σ n, Game (Fin n)

def parse (t : Tape) : Option Source :=
  match adjacency.decode t with
  | some ⟨n,b⟩ => if h : admissible b then some ⟨n,game b h⟩ else none
  | none => none

def matrix (g : Game (Fin n)) : Matrix n := fun i j => decide (i ∈ g.incoming j)

def write (g : Game (Fin n)) : Tape := adjacency.put ⟨n,matrix g⟩

theorem parse_write (g : Game (Fin n)) : parse (write g) = some ⟨n,g⟩ := by
  have hi : incoming (matrix g) = g.incoming := by
    funext j
    ext i
    simp [incoming,matrix]
  have ho : outgoing (matrix g) = g.outgoing := by
    funext i
    ext j
    simp [outgoing,matrix,g.consistent]
  have h : admissible (matrix g) := by
    rw [admissible,hi,ho]
    exact ⟨g.indegree,g.outdegree⟩
  have he : game (matrix g) h = g := by
    cases g
    simp only [game,hi,ho]
  simp only [parse,write,decode_put,dite_eq_left h,he]

theorem write_length (g : Game (Fin n)) : (write g).length = n+1+n*n := by
  have vec : ∀ k (b : Fin k → Fin n → Bool),
      (((flag.vec n).vec k).put b).length = n*k := by
    intro k b
    induction k with
    | zero => simp [Codec.vec,Codec.empty]
    | succ k ih =>
      change ((flag.vec n).put (b 0) ++ ((flag.vec n).vec k).put (Fin.tail b)).length = _
      rw [List.length_append,flags_length,ih,Nat.mul_succ,add_comm]
  change (count.put n ++ ((flag.vec n).vec n).put (matrix g)).length = _
  rw [List.length_append,count_length,vec]

end ThresholdMarket.Wire

#print axioms ThresholdMarket.Wire.Matrix
#print axioms ThresholdMarket.Wire.adjacency
#print axioms ThresholdMarket.Wire.incoming
#print axioms ThresholdMarket.Wire.outgoing
#print axioms ThresholdMarket.Wire.admissible
#print axioms ThresholdMarket.Wire.game
#print axioms ThresholdMarket.Wire.Source
#print axioms ThresholdMarket.Wire.parse
#print axioms ThresholdMarket.Wire.matrix
#print axioms ThresholdMarket.Wire.write
#print axioms ThresholdMarket.Wire.parse_write
#print axioms ThresholdMarket.Wire.write_length
