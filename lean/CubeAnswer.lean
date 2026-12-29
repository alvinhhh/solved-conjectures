import CubeLayerCount
import CubeRestrict
import CubeOwners
import CubeFaces
import CubeSelect
import CubeDoubles
import CubeChanges
import CubeCoordinate
import CubePartners

/-! The tight counts in dimension r + 3 force precisely the two layer
types that are incompatible on opposite sides of a coordinate. -/
namespace CubeLayer
open scoped Classical
variable {n r q : ℕ}

private def Pattern {C : Type} (R : LayerMarks n C) (i : Fin n) (b : Bool) :
    Option (Fin n) → Prop
  | none =>
    (∀ x : Vertex n, x i = b → (i ∈ marked R (antipode x i) ↔ i ∈ marked R x)) ∧
    ∃ p : ℕ, p < 2 ∧ ∀ x : Vertex n, x i = b → (i ∈ marked R x ↔ parity x = p)
  | some k =>
    k ≠ i ∧ ∃ v : Bool, ∀ x : Vertex n, x i = b → (i ∈ marked R x ↔ x k = v)

/-- A cover meeting the elementary lower bound would induce a marked
configuration, with all overlaps on the short diagonals ruled out. -/
theorem layer_data (hr : 2 ≤ r) (hn : n = r + 3)
    {E : Edges n (Fin (2 ^ r))} (h : Cover r E) :
    ∃ (R : LayerMarks n (Fin (2 ^ r))) (T : Targets n),
      Shape (marked R) T ∧ Pairs R T ∧ EdgeUnique E ∧ FaceUnique E ∧ Forces E R := by
  obtain ⟨hf, hu, he⟩ := face_facts hn h
  obtain ⟨hex, hd, ho⟩ := diagonal_facts hr hn h
  obtain ⟨R, hc, hforce, ha, count⟩ := choose_marks hn h hex hd ho he
  have types : ∀ i b, ∃ t, Pattern R i b t := by
    intro i b
    rcases double_parity (by omega) hc hu hforce h.symm ha (count i b) with single | pair
    · obtain ⟨k, hk⟩ := coordinate_on_layer (single_change hr hn h hc hu hforce single)
      exact ⟨some k, hk⟩
    · exact ⟨none, pair⟩
  let T : Targets n := fun i b => (types i b).choose
  have pat (i : Fin n) (b : Bool) : Pattern R i b (T i b) := (types i b).choose_spec
  have par (i : Fin n) (b : Bool) (e : T i b = none) : Pattern R i b none :=
    e ▸ pat i b
  have shape : Shape (marked R) T := by
    constructor
    · intro i b e
      exact (par i b e).2
    · intro i b k e
      have p := pat i b
      rw [e] at p
      exact p
  exact ⟨R, T, shape, shape_pairs hr hn h hc ha shape (fun i b e => (par i b e).1),
    hu, hf, hforce⟩

/-- Selvaraja §5.5. For r ≥ 2, no cover of the long-distance graph by at most 2^r
co-chordal graphs exists once the codimension is at least three. -/
theorem strict_cover (hr : 2 ≤ r) (hn : r + 3 ≤ n)
    {E : Edges n (Fin q)} (h : Cover r E) : 2 ^ r + 1 ≤ q := by
  by_contra small
  obtain ⟨F, hF⟩ := restrict_cover hn (by omega) h
  obtain ⟨R, T, hs, hp, hu, hf, hforce⟩ := layer_data hr rfl hF
  exact no_configuration (by omega) hs hp hu hf hforce

end CubeLayer
