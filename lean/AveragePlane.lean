import AveragePlaneCore
import AveragePlaneParameters
import AverageCompletion

noncomputable section
namespace Transport.Average

/-- Finite affine-plane lower bound in the dense regime. -/
theorem dense_plane_lower {m n q : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hq : q.Prime) (hbudget : (q:ℝ)^2+2*q*((n:ℝ)/m) ≤ n)
    (hqd : (n:ℝ)/m < q) :
    (q:ℝ)^3/((n:ℝ)/m)-(q:ℝ)^2 ≤ D m n := by
  let : Fact q.Prime := ⟨hq⟩
  let d : ℝ := (n:ℝ)/m
  let k := planeClasses q d
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd : 1 ≤ d := (le_div_iff₀ hm0).mpr (by simpa using (show (m:ℝ) ≤ n by exact_mod_cast hmn))
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hk := planeClasses_spec hd hqd
  have hreserve := plane_reserve hm hmn hbudget hqd
  have ha : Fintype.card (PlaneLine q k) ≤ m := by
    simpa [PlaneLine, Fintype.card_prod, ZMod.card, k, d] using hreserve.1
  have hs : ((Finset.univ.filter fun l : PlaneLine q k =>
        ∑ p, planeMatrix q k d l p < (n:ℝ)/m).card : ℝ) ≤
        ((m:ℝ)-Fintype.card (PlaneLine q k))*((n:ℝ)/m) := by
    have hslack : ((Finset.univ.filter fun l : PlaneLine q k =>
        ∑ p, planeMatrix q k d l p < d).card : ℝ) ≤ q := by
      exact_mod_cast (planeMatrix_slack (k := k) (d := d) hq.pos)
    exact hslack.trans (by simpa [PlaneLine, Fintype.card_prod, ZMod.card, k, d]
      using hreserve.2)
  have hc := complete hm hmn (planeMatrix q k d) ha
    (planeMatrix_nonneg hq.pos hd0 hk.2.1)
    (planeMatrix_col hq.pos d)
    (planeMatrix_row_le hq.pos hk.2.2)
    (planeMatrix_free hk.1 d) hs
  rw [planeMatrix_edges hq.pos hd0 hk.2.1] at hc
  have he : ((k:ℝ)+1)*(q:ℝ)^2 ≤ (q:ℝ)^2+D m n := by
    exact_mod_cast (show (k+1)*q^2 ≤ q^2+D m n by
      simpa [PlanePoint, Fintype.card_prod, ZMod.card, pow_two] using hc)
  have hD : (k:ℝ)*(q:ℝ)^2 ≤ D m n := by nlinarith
  exact (planeClasses_lower hd hqd).trans hD

end Transport.Average
