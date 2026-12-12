import SplcExistence
import SplcInput

/-! Every valid rational table admits a report accepted by the executable
verifier. Its choices of minimum budget and maximum slope are internal. -/
namespace SplcMarket.Table

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder K]
  [Nonempty I] [Nonempty J] [Nonempty K] {D : Table I J K} {ε : ℚ}

theorem Valid.totality (h : D.Valid) (he : 0 < ε) :
    ∃ x p, D.verify ε x p = true := by
  obtain ⟨x,p,hp⟩ := Market.exists_short (M := h.market)
    (B := D.B) (b := D.floorBudget) (W := D.peak) rfl rfl rfl he
  exact ⟨x,p,h.represents.check_short rfl rfl he hp⟩

theorem Valid.decode [DecidableEq I] (h : D.Valid) (he : 0 < ε)
    {w : Market.Key I J K → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hr : ∀ t, |h.market.onCube w t - w t| ≤ h.market.target ε) (u : I) :
    let M := h.market
    let s := Market.quantize (M.fromCube w) (M.mesh (M.accuracy ε)) u
    ∃ x p, D.verify ε x p = true ∧
      (∀ j, (x j : ℝ) = M.allocation s (M.tolerance ε) j) ∧
      (∀ i j, (p i j : ℝ) = s.p i j) := by
  obtain ⟨x,p,hp,hx,hq⟩ := Market.short_of_cube (M := h.market)
    (B := D.B) (b := D.floorBudget) (W := D.peak) rfl rfl rfl he hw hr u
  exact ⟨x,p,h.represents.check_short rfl rfl he hp,hx,hq⟩

end SplcMarket.Table

#print axioms SplcMarket.Table.Valid.totality
#print axioms SplcMarket.Table.Valid.decode
