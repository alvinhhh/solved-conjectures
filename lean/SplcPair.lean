import SplcOutput
import SplcCube

/-! Explicit rational constants for the search relation. -/
noncomputable section
namespace SplcMarket.Market

/-- Rational form of the scaling factor, computed before finding a state. -/
def beta (m : ℕ) (B b W ε : ℚ) :=
  let u := (m : ℚ) * B * W
  let l := 2 * (u + 1) / b
  let d := (m : ℚ) + 2 / l
  let loss := 2 + d * u / b
  b / (b + d * min 1 (ε / loss))

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {M : Market I J K} {B b W ε : ℚ}

theorem beta_eq (hB : (B : ℝ) = M.B) (hb : (b : ℝ) = M.b) (hW : (W : ℝ) = M.W) :
    (beta (Fintype.card J) B b W ε : ℝ) = M.scale (M.tolerance ε) := by
  simp only [beta, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_min,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, hB,hb,hW,scale,tolerance,loss,D,L,U]

theorem beta_on_grid (hB : (B : ℝ) = M.B) (hb : (b : ℝ) = M.b) (hW : (W : ℝ) = M.W)
    (he : 0 < ε) :
    OnGrid (beta (Fintype.card J) B b W ε).den (M.scale (M.tolerance ε)) := by
  have eq := beta_eq (ε := ε) hB hb hW
  rw [← eq]
  apply rat_grid
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [eq]
  have hp : 0 < M.tolerance ε := lt_min zero_lt_one (div_pos (Rat.cast_pos.mpr he) M.loss_pos)
  unfold scale
  exact div_nonneg M.b_pos.le (add_nonneg M.b_pos.le (mul_nonneg M.D_pos.le hp.le))

/-- The common upper bound on reduced denominators. -/
def limit (M : Market I J K) (B b W ε : ℚ) :=
  (beta (Fintype.card J) B b W ε).den * M.mesh (M.accuracy ε)

def target (M : Market I J K) (ε : ℝ) :=
  M.accuracy ε / (4 * Fintype.card I * M.height)

variable [Nonempty I]

theorem target_pos (M : Market I J K) {a : ℝ} (ha : 0 < a) : 0 < M.target a := by
  have := M.height_pos
  exact div_pos (M.accuracy_pos ha) (by positivity)

/-- Every sufficiently small cube residual leads to an answer within the
input's exact output limits, even if projection introduces other denominators. -/
theorem short_of_cube [DecidableEq I] (hB : (B : ℝ) = M.B) (hb : (b : ℝ) = M.b) (hW : (W : ℝ) = M.W)
    (he : 0 < ε) {w : Key I J K → ℝ} (hw : ∀ t, 0 ≤ w t)
    (h : ∀ t, |M.onCube w t - w t| ≤ M.target ε) (u : I) :
    let t := quantize (M.fromCube w) (M.mesh (M.accuracy ε)) u
    ∃ x p, M.ShortPair ε (M.limit B b W ε) x p ∧
      (∀ j, (x j : ℝ) = M.allocation t (M.tolerance ε) j) ∧
      (∀ i j, (p i j : ℝ) = t.p i j) := by
  have ha : 0 < (ε : ℝ) := Rat.cast_pos.mpr he
  have hr := M.cube_transfer hw (M.accuracy_pos ha).le h
  exact hr.short_pair ha (Rat.den_pos _) (beta_on_grid hB hb hW he) u

end SplcMarket.Market
end

#print axioms SplcMarket.Market.beta
#print axioms SplcMarket.Market.beta_eq
#print axioms SplcMarket.Market.beta_on_grid
#print axioms SplcMarket.Market.limit
#print axioms SplcMarket.Market.target
#print axioms SplcMarket.Market.target_pos
#print axioms SplcMarket.Market.short_of_cube
