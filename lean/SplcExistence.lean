import SplcBrouwer
import SplcPair

/-! Existence, including the precise rational output convention. -/
noncomputable section
namespace SplcMarket.Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] {M : Market I J K} {B b W ε : ℚ}

/-- The declared denominator and numerator bounds work for arbitrarily small
positive rational errors. Only the total budget, its lower individual bound and
the slope bound need be rational for this existence statement. -/
theorem exists_short (hB : (B : ℝ) = M.B) (hb : (b : ℝ) = M.b)
    (hW : (W : ℝ) = M.W) (he : 0 < ε) :
    ∃ x p, M.ShortPair ε (M.limit B b W ε) x p := by
  classical
  have ha : 0 < (ε : ℝ) := Rat.cast_pos.mpr he
  obtain ⟨s,h⟩ := M.has_zero_residual
  have h' := h.weaken (half_pos (M.accuracy_pos ha)).le
  obtain ⟨u⟩ : Nonempty I := inferInstance
  obtain ⟨x,p,hp,_⟩ := h'.short_pair ha (Rat.den_pos _) (beta_on_grid hB hb hW he) u
  exact ⟨x,p,hp⟩

end SplcMarket.Market
end

#print axioms SplcMarket.Market.exists_short
