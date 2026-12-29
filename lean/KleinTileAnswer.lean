import KleinTileStar
import KleinTileFibres
import KleinTileProducts

/-! The complete spectrum family under the finite geometry and
character identities. -/

namespace KleinTile

variable {V I Y : Type} [AddCommGroup V] [DecidableEq V] [Fintype I] [Fintype Y]
    {P : Geometry V I} {A : Stack P Y} {S : Finset (V × Y)}

theorem Orthogonal.classify (K : Circuit P) (h : Orthogonal A S) :
    ∃ a, S = K.star a ×ˢ (Finset.univ : Finset Y) := by
  obtain ⟨D,n,eq,cl⟩ := h.cylinder
  obtain ⟨a,rfl⟩ := K.classify n cl
  exact ⟨a,eq⟩

theorem spectrum_iff {K : Circuit P} (h : Standard K A) :
    Orthogonal A S ↔ ∃ a, S = K.star a ×ˢ (Finset.univ : Finset Y) := by
  refine ⟨fun e => e.classify K, ?_⟩
  rintro ⟨a,rfl⟩
  exact h.spectrum a


end KleinTile
