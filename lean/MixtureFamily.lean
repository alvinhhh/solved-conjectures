import MixtureMany
import MixtureCone
import MixtureQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables true
set_option linter.unusedTactic true
set_option maxHeartbeats 800000

noncomputable section

namespace DisjointMixture
open MeasureTheory Set
open scoped BigOperators

private theorem family_S_nonneg (ρ : Measure ℝ) (x : ℝ) : 0 ≤ S ρ x :=
  ENNReal.toReal_nonneg

private theorem family_S_antitone (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {x y : ℝ} (hxy : x ≤ y) : S ρ y ≤ S ρ x := by
  exact measureReal_mono (Ioi_subset_Ioi hxy) (measure_ne_top _ _)

private theorem family_T_zero {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {x : ℝ} (hs : S ρ x = 0) : T ρ x = 0 := by
  apply setIntegral_measure_zero
  exact (measureReal_eq_zero_iff (measure_ne_top ρ (Ioi x))).mp hs

private theorem family_residual_formula {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hi : Integrable (fun u : ℝ => u) ρ) {x : ℝ} (hx : x ≠ 0)
    (hs : S ρ x ≠ 0) : residual ρ x + 1 = T ρ x / (x * S ρ x) := by
  unfold residual
  rw [integral_sub hi.restrict (integrable_const x), setIntegral_const]
  change ((T ρ x - S ρ x * x) / S ρ x) / x + 1 =
    T ρ x / (x * S ρ x)
  field_simp [hx, hs]
  ring

/-- The two-age determinant remains valid when a tail has zero probability. -/
theorem dgmrl_iff_determinant (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hi : Integrable (fun u : ℝ => u) ρ) :
    DGMRL ρ ↔ ∀ x y : ℝ, 0 < x → x < y →
      0 ≤ y * S ρ y * T ρ x - x * S ρ x * T ρ y := by
  constructor
  · intro h x y hx hxy
    have hy : 0 < y := lt_trans hx hxy
    by_cases hsy : S ρ y = 0
    · simp [hsy, family_T_zero hsy]
    · have hsypos : 0 < S ρ y :=
        lt_of_le_of_ne (family_S_nonneg ρ y) (Ne.symm hsy)
      have hsxpos : 0 < S ρ x :=
        lt_of_lt_of_le hsypos (family_S_antitone ρ hxy.le)
      have hres := add_le_add_left (h ⟨hx, hsxpos⟩ ⟨hy, hsypos⟩ hxy.le) 1
      rw [family_residual_formula hi hy.ne' hsypos.ne',
        family_residual_formula hi hx.ne' hsxpos.ne'] at hres
      have hmul := (div_le_div_iff₀ (mul_pos hy hsypos)
        (mul_pos hx hsxpos)).mp hres
      nlinarith only [hmul]
  · intro h x hx y hy hxy
    by_cases heq : x = y
    · subst y
      exact le_rfl
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      have hdet := h x y hx.1 hlt
      have hratio : T ρ y / (y * S ρ y) ≤ T ρ x / (x * S ρ x) := by
        apply (div_le_div_iff₀ (mul_pos hy.1 hy.2) (mul_pos hx.1 hx.2)).mpr
        nlinarith only [hdet]
      rw [← family_residual_formula hi hy.1.ne' hy.2.ne',
        ← family_residual_formula hi hx.1.ne' hx.2.ne'] at hratio
      linarith only [hratio]

variable {ι : Type*} [Fintype ι]

def family_diagonal (μ : ι → Measure ℝ) (i : ι) (x y : ℝ) : ℝ :=
  y * S (μ i) y * T (μ i) x - x * S (μ i) x * T (μ i) y

def family_cross (μ : ι → Measure ℝ) (i j : ι) (x y : ℝ) : ℝ :=
  y * (S (μ i) y * T (μ j) x + S (μ j) y * T (μ i) x) -
    x * (S (μ i) x * T (μ j) y + S (μ j) x * T (μ i) y)

private def pair_weights (i j : ι) (a : ℝ) : ι → ℝ := by
  classical
  exact fun k => (if k = i then a else 0) + (if k = j then 1 - a else 0)

omit [Fintype ι] in
private theorem pair_weights_nonneg (i j : ι) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ∀ k, 0 ≤ pair_weights i j a k := by
  classical
  intro k
  unfold pair_weights
  exact add_nonneg (by split_ifs <;> linarith only [ha0])
    (by split_ifs <;> linarith only [ha1])

private theorem pair_weights_sum (i j : ι) (a : ℝ) (f : ι → ℝ) :
    (∑ k, pair_weights i j a k * f k) = a * f i + (1 - a) * f j := by
  classical
  simp only [pair_weights, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp

private theorem pair_weights_total (i j : ι) (a : ℝ) :
    ∑ k, pair_weights i j a k = 1 := by
  have h := pair_weights_sum i j a (fun _ => 1)
  simp only [mul_one] at h
  linarith only [h]

private theorem pair_S (μ : ι → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    (i j : ι) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : ℝ) :
    S (many μ (pair_weights i j a)) x = a * S (μ i) x + (1 - a) * S (μ j) x := by
  rw [many_S μ _ (pair_weights_nonneg i j ha0 ha1), pair_weights_sum]

private theorem pair_T (μ : ι → Measure ℝ)
    (hi : ∀ k, Integrable (fun u : ℝ => u) (μ k))
    (i j : ι) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : ℝ) :
    T (many μ (pair_weights i j a)) x = a * T (μ i) x + (1 - a) * T (μ j) x := by
  rw [many_T μ _ (pair_weights_nonneg i j ha0 ha1) hi, pair_weights_sum]

private theorem pair_determinant (μ : ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)]
    (hi : ∀ k, Integrable (fun u : ℝ => u) (μ k))
    (i j : ι) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x y : ℝ) :
    y * S (many μ (pair_weights i j a)) y * T (many μ (pair_weights i j a)) x -
      x * S (many μ (pair_weights i j a)) x * T (many μ (pair_weights i j a)) y =
      family_diagonal μ i x y * a ^ 2 + family_cross μ i j x y * a * (1 - a) +
        family_diagonal μ j x y * (1 - a) ^ 2 := by
  rw [pair_S μ i j ha0 ha1 y, pair_T μ hi i j ha0 ha1 x,
    pair_S μ i j ha0 ha1 x, pair_T μ hi i j ha0 ha1 y]
  unfold family_diagonal family_cross
  ring

private theorem weighted_linear (w f g : ι → ℝ) (c d : ℝ) :
    (∑ k, w k * (c * f k + d * g k)) =
      c * (∑ k, w k * f k) + d * (∑ k, w k * g k) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Every failure in a finite mixture is witnessed by at most two components. -/
theorem many_dgmrl_iff_quadratic (μ : ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)]
    (hi : ∀ k, Integrable (fun u : ℝ => u) (μ k)) :
    (∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → (∑ k, w k) = 1 → DGMRL (many μ w)) ↔
      ∀ (i j : ι) (x y : ℝ), 0 < x → x < y →
        ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          0 ≤ family_diagonal μ i x y * a ^ 2 +
            family_cross μ i j x y * a * (1 - a) +
            family_diagonal μ j x y * (1 - a) ^ 2 := by
  constructor
  · intro h i j x y hx hxy a ha0 ha1
    let : IsProbabilityMeasure (many μ (pair_weights i j a)) :=
      many_prob μ _ (pair_weights_nonneg i j ha0 ha1) (pair_weights_total i j a)
    have hd := (dgmrl_iff_determinant _ (many_integrable μ _ hi)).mp
      (h _ (pair_weights_nonneg i j ha0 ha1) (pair_weights_total i j a)) x y hx hxy
    rwa [pair_determinant μ hi i j ha0 ha1 x y] at hd
  · intro h w hw hs
    let ρ : Measure ℝ := many μ w
    let : IsProbabilityMeasure ρ := many_prob μ w hw hs
    apply (dgmrl_iff_determinant ρ (many_integrable μ w hi)).mpr
    intro x y hx hxy
    by_contra hn
    have hneg : y * S ρ y * T ρ x - x * S ρ x * T ρ y < 0 := lt_of_not_ge hn
    have hsx0 : S ρ x ≠ 0 := by
      intro hz
      simp [hz, family_T_zero hz] at hneg
    have hsy0 : S ρ y ≠ 0 := by
      intro hz
      simp [hz, family_T_zero hz] at hneg
    have hsx : 0 < S ρ x := lt_of_le_of_ne (family_S_nonneg ρ x) hsx0.symm
    have hsy : 0 < S ρ y := lt_of_le_of_ne (family_S_nonneg ρ y) hsy0.symm
    have hy : 0 < y := lt_trans hx hxy
    have hdx : 0 < x * S ρ x := mul_pos hx hsx
    have hdy : 0 < y * S ρ y := mul_pos hy hsy
    have hratio : T ρ x / (x * S ρ x) < T ρ y / (y * S ρ y) := by
      apply (div_lt_div_iff₀ hdx hdy).mpr
      nlinarith only [hneg]
    obtain ⟨r, hrx, hry⟩ := exists_between hratio
    let u : ι → ℝ := fun k => 1 * T (μ k) x + (-(r * x)) * S (μ k) x
    let v : ι → ℝ := fun k => (r * y) * S (μ k) y + (-1) * T (μ k) y
    have hu : (∑ k, w k * u k) < 0 := by
      dsimp only [u]
      rw [weighted_linear, ← many_T μ w hw hi x, ← many_S μ w hw x]
      have hbelow := (div_lt_iff₀ hdx).mp hrx
      change 1 * T ρ x + (-(r * x)) * S ρ x < 0
      nlinarith only [hbelow]
    have hv : (∑ k, w k * v k) < 0 := by
      dsimp only [v]
      rw [weighted_linear, ← many_S μ w hw y, ← many_T μ w hw hi y]
      have habove := (lt_div_iff₀ hdy).mp hry
      change (r * y) * S ρ y + (-1) * T ρ y < 0
      nlinarith only [habove]
    obtain ⟨i, j, a, ha0, ha1, hui, hvi⟩ := two_strict u v w hw hu hv
    let σ : Measure ℝ := many μ (pair_weights i j a)
    let : IsProbabilityMeasure σ :=
      many_prob μ _ (pair_weights_nonneg i j ha0.le ha1.le) (pair_weights_total i j a)
    have hσu : T σ x - r * x * S σ x < 0 := by
      have heq : T σ x - r * x * S σ x = a * u i + (1 - a) * u j := by
        dsimp only [σ, u]
        rw [pair_T μ hi i j ha0.le ha1.le x, pair_S μ i j ha0.le ha1.le x]
        ring
      rw [heq]
      exact hui
    have hσv : r * y * S σ y - T σ y < 0 := by
      have heq : r * y * S σ y - T σ y = a * v i + (1 - a) * v j := by
        dsimp only [σ, v]
        rw [pair_S μ i j ha0.le ha1.le y, pair_T μ hi i j ha0.le ha1.le y]
        ring
      rw [heq]
      exact hvi
    have hσx0 : S σ x ≠ 0 := by
      intro hz
      simp [hz, family_T_zero hz] at hσu
    have hσy0 : S σ y ≠ 0 := by
      intro hz
      simp [hz, family_T_zero hz] at hσv
    have hσx : 0 < S σ x := lt_of_le_of_ne (family_S_nonneg σ x) hσx0.symm
    have hσy : 0 < S σ y := lt_of_le_of_ne (family_S_nonneg σ y) hσy0.symm
    have hleft := mul_neg_of_neg_of_pos hσu (mul_pos hy hσy)
    have hright := mul_neg_of_neg_of_pos hσv (mul_pos hx hσx)
    have hpairneg : y * S σ y * T σ x - x * S σ x * T σ y < 0 := by
      nlinarith only [hleft, hright]
    have hpair := h i j x y hx hxy a ha0.le ha1.le
    have hpairdet : 0 ≤ y * S σ y * T σ x - x * S σ x * T σ y := by
      dsimp only [σ]
      rwa [pair_determinant μ hi i j ha0.le ha1.le x y]
    exact (not_le_of_gt hpairneg) hpairdet

/-- The exact DGMRL criterion for all finite mixtures, without support separation. -/
theorem many_dgmrl_iff (μ : ι → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    (hi : ∀ k, Integrable (fun u : ℝ => u) (μ k)) :
    (∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → (∑ k, w k) = 1 → DGMRL (many μ w)) ↔
      ∀ (i j : ι) (x y : ℝ), 0 < x → x < y →
        0 ≤ family_diagonal μ i x y ∧ 0 ≤ family_diagonal μ j x y ∧
          -2 * Real.sqrt (family_diagonal μ i x y * family_diagonal μ j x y) ≤
            family_cross μ i j x y := by
  rw [many_dgmrl_iff_quadratic μ hi]
  constructor
  · intro h i j x y hx hxy
    exact (two_by_two (family_diagonal μ i x y) (family_diagonal μ j x y)
      (family_cross μ i j x y)).mp (h i j x y hx hxy)
  · intro h i j x y hx hxy
    exact (two_by_two (family_diagonal μ i x y) (family_diagonal μ j x y)
      (family_cross μ i j x y)).mpr (h i j x y hx hxy)

#print axioms dgmrl_iff_determinant
#print axioms many_dgmrl_iff_quadratic
#print axioms many_dgmrl_iff

end DisjointMixture
