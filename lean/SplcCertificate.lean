import SplcCell
import SplcCompute

/-! A finite certificate decodes to a pair accepted by the executable
verifier. Both sides use the same parsed table and precision. -/
namespace SplcMarket.Table

open Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K] [LinearOrder K] [DecidableEq I]
    {n : ℕ} {D : Table I J K} {ε : ℚ}

theorem Valid.evaluate (h : D.Valid) (he : 0 < ε)
    (w : Key I J K → ℚ) (hw : ∀ t, 0 ≤ w t)
    (hr : ∀ t, |(D.updateQ w t : ℝ) - w t| ≤ h.market.target ε) (u : I) :
    D.verify ε (D.roundedAmount ε w) (D.roundedPrice ε w u) = true := by
  simp only [h.update_cast] at hr
  obtain ⟨x,p,hv,hx,hp⟩ := h.decode he (w := fun t => w t)
    (fun t => Rat.cast_nonneg.mpr (hw t)) hr u
  have h₁ : D.roundedAmount ε w = x :=
    funext fun j => Rat.cast_inj.mp ((h.amount_exact ε w u j).trans (hx j).symm)
  have h₂ : D.roundedPrice ε w u = p :=
    funext fun i => funext fun j =>
      Rat.cast_inj.mp ((h.price_exact ε w u i j).trans (hp i j).symm)
  rwa [h₁,h₂]

theorem Valid.certificate (h : D.Valid) (he : 0 < ε)
    (e : Key I J K ≃ Fin n) (u : I) :
    (∃ (v : Fin (n+1) → Fin n → Fin (D.resolution ε+1)) (a : Fin (n+1)), D.cell e v a = true) ∧
    ∀ (v : Fin (n+1) → Fin n → Fin (D.resolution ε+1)) (a : Fin (n+1)),
      D.cell e v a = true →
      let w := coordinates e (v a)
      D.verify ε (D.roundedAmount ε w) (D.roundedPrice ε w u) = true := by
  refine ⟨h.cell_exists he e,?_⟩
  intro v a hs
  obtain ⟨hv,ha⟩ := (h.cell_iff e he v a).mp hs
  obtain ⟨x,p,hv',hx,hp⟩ := h.simplex_decode he e hv ha u
  let w := coordinates e (v a)
  have hw : h.rounded ε w u = quantize (h.market.fromCube
      (Grid.point e (D.resolution ε) (v a))) (h.market.mesh (h.market.accuracy ε)) u := by
    rw [rounded,show (fun t => (w t : ℝ)) = _ from coordinates_cast e (v a)]
  have h₁ : D.roundedAmount ε w = x := by
    funext j
    apply (Rat.cast_inj (α := ℝ)).mp
    rw [h.amount_exact ε w u,hw,hx]
  have h₂ : D.roundedPrice ε w u = p := by
    funext i j
    apply (Rat.cast_inj (α := ℝ)).mp
    rw [h.price_exact ε w u,hw,hp]
  change D.verify ε (D.roundedAmount ε w) (D.roundedPrice ε w u) = true
  rwa [h₁,h₂]

end SplcMarket.Table

#print axioms SplcMarket.Table.Valid.evaluate
#print axioms SplcMarket.Table.Valid.certificate
