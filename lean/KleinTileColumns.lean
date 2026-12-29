import KleinTileMatrix
import KleinTileRows
import KleinTileSigns

/-! From matrix orthogonality to horizontal multiplicity constraints. -/

namespace KleinTile

variable {V I Y : Type} [AddCommGroup V] [DecidableEq V] [Fintype I] [Fintype Y]
    {P : Geometry V I} {A : Stack P Y} {S : Finset (V × Y)}

theorem Orthogonal.row_vanish (h : Orthogonal A S) : Rows P S := by
  intro z hz
  obtain ⟨y,hy⟩ := A.cover z hz
  have ne : 0 ≠ z := by
    rintro rfl
    exact P.nonzero hz
  have e := h.rows y 0 (P.contains _) y z hy (Or.inr ne)
  simp only [A.entry_difference] at e
  exact e

theorem Orthogonal.repetition (h : Orthogonal A S)
    (v z : V) (hz : z ∈ P.Z) (hv : 0 < mass S v) (hw : 0 < mass S (v+z)) :
    2 ≤ deg (P.block ∘ A.layer) z := by
  obtain ⟨s,hs⟩ := exists_of_positive S hv
  obtain ⟨t,ht⟩ := exists_of_positive S hw
  have ne : (v,s) ≠ (v+z,t) := by
    intro e
    have e' : v = v+z := congrArg Prod.fst e
    have e'' : 0 = z := add_left_cancel ((add_zero v).trans e')
    exact P.nonzero (e''.symm ▸ hz)
  have col := h.columns _ hs _ ht ne
  have cancel : v+(v+z) = z := by rw [← add_assoc,P.double,zero_add]
  refine at_least_two _ _ (A.cover z hz)
    (fun y => A.factor (v,s) (v+z,t) y * 8) ?_ ?_
  · exact fun y => mul_ne_zero (A.factor_ne _ _ y) (by decide)
  · simp only [A.block_product,cancel] at col
    exact col

theorem Orthogonal.full_mass (h : Orthogonal A S) (v : V) (hv : 0 < mass S v) :
    mass S v = 8 := by
  have eq := rigidity P.block P.Z (fun z => mass S (v+z)) A.layer (8-mass S v)
    P.all A.eight P.regular (fun _ => mass_nn S _)
    (uniform_away P S h.size h.row_vanish v) (fun z hz => h.repetition v z hz hv)
  omega


end KleinTile
