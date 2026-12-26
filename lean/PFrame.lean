import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Equality in the projective 600-cell energy bound for Borel probability measures. -/

noncomputable section

namespace PFrame

open MeasureTheory TopologicalSpace Filter

section Nodes
def a : ℝ := (3 - Real.sqrt 5) / 2

def b : ℝ := (3 + Real.sqrt 5) / 2

def Node (t : ℝ) : Prop := t = 0 ∨ t = a ∨ t = 1 ∨ t = b ∨ t = 4

theorem node_sum : a + b = 3 := by unfold a b; ring

theorem node_product : a * b = 1 := by
  unfold a b
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

theorem node_order : 0 < a ∧ a < 1 ∧ 1 < b ∧ b < 4 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have h₁ : 1 < Real.sqrt 5 := by nlinarith
  have h₂ : Real.sqrt 5 < 3 := by nlinarith
  unfold a b
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem quadratic (t : ℝ) : t ^ 2 - 3 * t + 1 = (t - a) * (t - b) := by
  nlinarith only [congrArg (fun s : ℝ => t * s) node_sum, node_product]

def Q (t : ℝ) : ℝ := t * (t - 4) * (t - 1) ^ 2 * (t ^ 2 - 3 * t + 1) ^ 2

theorem Q_neg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) (hn : ¬Node t) : Q t < 0 := by
  simp only [Node, not_or] at hn
  obtain ⟨h₀, ha, h₁, hb, h₄⟩ := hn
  have hp := lt_of_le_of_ne ht.1 (Ne.symm h₀)
  have hm := sub_neg.mpr (lt_of_le_of_ne ht.2 h₄)
  rw [Q, quadratic]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp hm) (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)))
    (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)))

def W : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t - 1
  | n + 2, t => (t - 2) * W (n + 1) t - W n t

theorem continuous_W (k : ℕ) : Continuous (W k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id.sub continuous_const
  | more k h₀ h₁ =>
    have he : W (k + 2) = fun t => (t - 2) * W (k + 1) t - W k t := by
      funext t
      rw [W]
    rw [he]
    exact ((continuous_id.sub continuous_const).mul h₁).sub h₀

def low : Finset ℕ := {1, 2, 3, 4}

def band : Finset ℕ := {1, 2, 3, 4, 5, 7, 8}

theorem low_subset_band : low ⊆ band := by decide

def series (s : Finset ℕ) (c₀ : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  c₀ + ∑ k ∈ s, c k * W k t

theorem continuous_series (s : Finset ℕ) (c₀ : ℝ) (c : ℕ → ℝ) :
    Continuous (series s c₀ c) :=
  continuous_const.add (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_W k))

def four (u v w r : ℝ) : ℕ → ℝ
  | 1 => u
  | 2 => v
  | 3 => w
  | 4 => r
  | _ => 0

theorem series_four (d u v w r t : ℝ) :
    series low d (four u v w r) t =
      d + u * W 1 t + v * W 2 t + w * W 3 t + r * W 4 t := by
  simp [series, low, four]
  ring

def B (t : ℝ) : ℝ := t * (t - 1) * (t ^ 2 - 3 * t + 1)

theorem B_series : B = series low 1 (four 3 4 3 1) := by
  funext t
  rw [series_four]
  simp only [B, W]
  ring

theorem B_four : B 4 = 60 := by norm_num [B]

theorem B_off_diagonal {t : ℝ} (hn : Node t) (h : t ≠ 4) : B t = 0 := by
  rw [B, quadratic]
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · exact (h rfl).elim

theorem fifth_identity (t : ℝ) :
    (t - 4) * B t = W 5 t - series low 0 (four 1 2 1 (-1)) t := by
  rw [series_four]
  simp only [B, W]
  ring

theorem fifth_on_nodes {t : ℝ} (ht : Node t) :
    W 5 t = series low 0 (four 1 2 1 (-1)) t := by
  rw [← sub_eq_zero, ← fifth_identity]
  by_cases h : t = 4
  · simp [h]
  · rw [B_off_diagonal ht h, mul_zero]

/-- The coefficients in the Newton basis in the order 0, a, 1, b, 4. -/
def newton (d u v w r t : ℝ) : ℝ :=
  d + u * t + v * t * (t - a) + w * t * (t - a) * (t - 1) +
    r * t * (t - a) * (t - 1) * (t - b)

def newtonMean (d u v w r : ℝ) : ℝ := d + u + (2 - a) * v + (3 - a) * w + r

def newtonCoeffs (u v w r : ℝ) : ℕ → ℝ :=
  four (u + (3 - a) * v + (6 - 2 * a) * w + 3 * r)
    (v + (4 - a) * w + 4 * r) (w + 3 * r) r

theorem newton_series (d u v w r : ℝ) :
    newton d u v w r = series low (newtonMean d u v w r) (newtonCoeffs u v w r) := by
  funext t
  have hl : t * (t - a) * (t - 1) * (t - b) = t * (t - 1) * (t ^ 2 - 3 * t + 1) := by
    rw [quadratic]
    ring
  unfold newton newtonMean newtonCoeffs
  rw [series_four, show r * t * (t - a) * (t - 1) * (t - b) =
    r * (t * (t - 1) * (t ^ 2 - 3 * t + 1)) by rw [← hl]; ring]
  simp only [W]
  ring

theorem newton_positive {u v w r : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hr : 0 < r)
    (k : ℕ) (hk : k ∈ low) : 0 < newtonCoeffs u v w r k := by
  have ha := node_order.2.1
  have h₁ : 0 < 3 - a := by linarith
  have h₂ : 0 < 6 - 2 * a := by linarith
  have h₃ : 0 < 4 - a := by linarith
  simp only [low, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp only [newtonCoeffs, four] <;> positivity

/-- The distribution on the five nodes for a line of the reference configuration. -/
def profile (g : ℝ → ℝ) : ℝ :=
  (15 * g 0 + 12 * g a + 20 * g 1 + 12 * g b + g 4) / 60

theorem golden_values {t : ℝ} (h : t ^ 2 - 3 * t + 1 = 0) :
    W 2 t = 0 ∧ W 3 t = 1 - t ∧ W 4 t = -1 ∧ W 5 t = 1 ∧
    W 6 t = t - 1 ∧ W 7 t = 0 ∧ W 8 t = 1 - t ∧ W 9 t = -1 := by
  have h₂ : W 2 t = 0 := by simp only [W]; nlinarith only [h]
  have h₃ : W 3 t = 1 - t := by rw [W, h₂]; simp only [W]; ring
  have h₄ : W 4 t = -1 := by rw [W, h₃, h₂]; nlinarith only [h]
  have h₅ : W 5 t = 1 := by rw [W, h₄, h₃]; ring
  have h₆ : W 6 t = t - 1 := by rw [W, h₅, h₄]; ring
  have h₇ : W 7 t = 0 := by rw [W, h₆, h₅]; nlinarith only [h]
  have h₈ : W 8 t = 1 - t := by rw [W, h₇, h₆]; ring
  have h₉ : W 9 t = -1 := by rw [W, h₈, h₇]; nlinarith only [h]
  exact ⟨h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

theorem profile_values :
    profile (W 1) = 0 ∧ profile (W 2) = 0 ∧ profile (W 3) = 0 ∧
    profile (W 4) = 0 ∧ profile (W 5) = 0 ∧ profile (W 6) = 1 ∧
    profile (W 7) = 0 ∧ profile (W 8) = 0 ∧ profile (W 9) = 0 := by
  obtain ⟨ha₂, ha₃, ha₄, ha₅, ha₆, ha₇, ha₈, ha₉⟩ :=
    golden_values (t := a) (by rw [quadratic]; simp)
  obtain ⟨hb₂, hb₃, hb₄, hb₅, hb₆, hb₇, hb₈, hb₉⟩ :=
    golden_values (t := b) (by rw [quadratic]; simp)
  simp only [profile, ha₂, ha₃, ha₄, ha₅, ha₆, ha₇, ha₈, ha₉, hb₂, hb₃, hb₄,
    hb₅, hb₆, hb₇, hb₈, hb₉]
  norm_num [W]
  repeat' apply And.intro
  all_goals linarith only [node_sum]

theorem profile_band (k : ℕ) (hk : k ∈ band) : profile (W k) = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, _, h₇, h₈, _⟩ := profile_values
  simp only [band, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end Nodes

section Measure
variable {X : Type*} [MeasurableSpace X]

def energy (μ : Measure X) (z : X × X → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ p, g (z p) ∂(μ.prod μ)

def row (μ : Measure X) (z : X × X → ℝ) (g : ℝ → ℝ) (x : X) : ℝ :=
  ∫ y, g (z (x, y)) ∂μ

variable [TopologicalSpace X]

def Contact (μ : Measure X) (z : X × X → ℝ) : Prop :=
  ∀ x ∈ μ.support, ∀ y ∈ μ.support, Node (z (x, y))

def Reference (ν : Measure X) (z : X × X → ℝ) : Prop :=
  ∀ x ∈ ν.support, ∀ g : ℝ → ℝ, Continuous g → row ν z g x = profile g

/-- The addition formula in a finite real basis; the normalization is explicit. -/
def Addition (z : X × X → ℝ) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (Y : Fin n → X → ℝ), (∀ i, Continuous (Y i)) ∧
    ∀ x y, (2 * (k : ℝ) + 1) * W k (z (x, y)) = ∑ i, Y i x * Y i y

theorem support_pair {μ : Measure X} [SFinite μ] {x y : X}
    (hx : x ∈ μ.support) (hy : y ∈ μ.support) : (x, y) ∈ (μ.prod μ).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hst)
  rw [Measure.prod_prod, CanonicallyOrderedAdd.mul_pos]
  exact ⟨(Measure.mem_support_iff_forall x).mp hx s hs,
    (Measure.mem_support_iff_forall y).mp hy t ht⟩

theorem ae_support [SecondCountableTopology X] (μ : Measure X) :
    ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae

theorem energy_congr [SecondCountableTopology X] {μ : Measure X} {z : X × X → ℝ}
    {f g : ℝ → ℝ} (hc : Contact μ z) (he : ∀ t, Node t → f t = g t) :
    energy μ z f = energy μ z g := by
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_support μ),
    Measure.quasiMeasurePreserving_snd.ae (ae_support μ)] with p hx hy
  exact he _ (hc p.1 hx p.2 hy)

variable [CompactSpace X] [OpensMeasurableSpace X]

theorem compact_integrable {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ}
    (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_series (μ : Measure X) [IsProbabilityMeasure μ] {v : X → ℝ} (hv : Continuous v)
    (s : Finset ℕ) (d : ℝ) (c : ℕ → ℝ) :
    (∫ x, series s d c (v x) ∂μ) = d + ∑ k ∈ s, c k * ∫ x, W k (v x) ∂μ := by
  have hi : ∀ k ∈ s, Integrable (fun x => c k * W k (v x)) μ :=
    fun k _ => (compact_integrable ((continuous_W k).comp hv)).const_mul _
  unfold series
  rw [integral_add (integrable_const d) (integrable_finsetSum s hi),
    integral_finsetSum s hi]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]

theorem row_series (μ : Measure X) [IsProbabilityMeasure μ] {z : X × X → ℝ} (hz : Continuous z)
    (s : Finset ℕ) (d : ℝ) (c : ℕ → ℝ) (x : X) :
    row μ z (series s d c) x = d + ∑ k ∈ s, c k * row μ z (W k) x :=
  integral_series μ (v := fun y => z (x, y)) (hz.comp (continuous_const.prodMk continuous_id)) s d c

theorem addition_energy (μ : Measure X) [IsProbabilityMeasure μ] {z : X × X → ℝ}
    {k n : ℕ} {Y : Fin n → X → ℝ} (hy : ∀ i, Continuous (Y i))
    (hid : ∀ x y, (2 * (k : ℝ) + 1) * W k (z (x, y)) = ∑ i, Y i x * Y i y) :
    (2 * (k : ℝ) + 1) * energy μ z (W k) =
      ∑ i, (∫ x, Y i x ∂μ) * (∫ x, Y i x ∂μ) := by
  have hi : ∀ i, Integrable (Y i) μ := fun i => compact_integrable (hy i)
  unfold energy
  rw [← integral_const_mul]
  calc
    _ = ∫ p, ∑ i, Y i p.1 * Y i p.2 ∂(μ.prod μ) :=
      integral_congr_ae (.of_forall fun p => hid p.1 p.2)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (hi i).mul_prod (hi i))]
      simp only [integral_prod_mul]

theorem addition_means {μ : Measure X} [IsProbabilityMeasure μ] {z : X × X → ℝ}
    {k n : ℕ} {Y : Fin n → X → ℝ} (hy : ∀ i, Continuous (Y i))
    (hid : ∀ x y, (2 * (k : ℝ) + 1) * W k (z (x, y)) = ∑ i, Y i x * Y i y)
    (he : energy μ z (W k) = 0) : ∀ i, (∫ x, Y i x ∂μ) = 0 := by
  have h := addition_energy μ hy hid
  rw [he, mul_zero] at h
  intro i
  exact eq_zero_of_mul_self_eq_zero
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp h.symm i
      (Finset.mem_univ i))

theorem moment_nonneg (μ : Measure X) [IsProbabilityMeasure μ] {z : X × X → ℝ}
    {k : ℕ} (ha : Addition z k) : 0 ≤ energy μ z (W k) := by
  obtain ⟨_, _, hy, hid⟩ := ha
  have h : 0 ≤ (2 * (k : ℝ) + 1) * energy μ z (W k) := by
    rw [addition_energy μ hy hid]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem row_zero {μ : Measure X} [IsProbabilityMeasure μ] {z : X × X → ℝ}
    {k : ℕ} (ha : Addition z k) (he : energy μ z (W k) = 0) (x : X) :
    row μ z (W k) x = 0 := by
  obtain ⟨n, Y, hy, hid⟩ := ha
  have hm := addition_means hy hid he
  apply (mul_eq_zero_iff_left (show 2 * (k : ℝ) + 1 ≠ 0 by positivity)).mp
  unfold row
  rw [← integral_const_mul]
  calc
    _ = ∫ y, ∑ i, Y i x * Y i y ∂μ := integral_congr_ae (.of_forall fun y => hid x y)
    _ = 0 := by
      have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun y => Y i x * Y i y) μ :=
        fun i _ => (compact_integrable (hy i)).const_mul _
      rw [integral_finsetSum _ hi]
      simp only [integral_const_mul, hm, mul_zero, Finset.sum_const_zero]

variable [SecondCountableTopology X]

theorem energy_series (μ : Measure X) [IsProbabilityMeasure μ] {z : X × X → ℝ} (hz : Continuous z)
    (s : Finset ℕ) (d : ℝ) (c : ℕ → ℝ) :
    energy μ z (series s d c) = d + ∑ k ∈ s, c k * energy μ z (W k) :=
  integral_series (μ.prod μ) hz s d c

theorem reference_energy {ν : Measure X} [IsProbabilityMeasure ν] {z : X × X → ℝ}
    (hz : Continuous z) (hν : Reference ν z) {g : ℝ → ℝ} (hg : Continuous g) :
    energy ν z g = profile g := by
  unfold energy
  have hi : Integrable (fun p => g (z p)) (ν.prod ν) := compact_integrable (hg.comp hz)
  rw [integral_prod (fun p => g (z p)) hi]
  calc
    _ = ∫ _ : X, profile g ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_support ν] with x hx
      exact hν x hx g hg
    _ = _ := by simp

theorem reference_series {ν : Measure X} [IsProbabilityMeasure ν] {z : X × X → ℝ}
    (hz : Continuous z) (hν : Reference ν z) {s : Finset ℕ} (hs : s ⊆ band)
    (d : ℝ) (c : ℕ → ℝ) : energy ν z (series s d c) = d := by
  rw [energy_series ν hz, Finset.sum_eq_zero, add_zero]
  intro k hk
  rw [reference_energy hz hν (continuous_W k), profile_band k (hs hk), mul_zero]

theorem reference_interpolation {ν : Measure X} [IsProbabilityMeasure ν] {z : X × X → ℝ}
    (hz : Continuous z) (hν : Reference ν z) {f : ℝ → ℝ} (hf : Continuous f)
    {s : Finset ℕ} (hs : s ⊆ band) {d : ℝ} {c : ℕ → ℝ}
    (hmatch : ∀ t, Node t → f t = series s d c t) : energy ν z f = d := by
  refine Eq.trans ?_ (reference_series hz hν hs d c)
  rw [reference_energy hz hν hf, reference_energy hz hν (continuous_series s d c)]
  unfold profile
  rw [hmatch 0 (by simp [Node]), hmatch a (by simp [Node]), hmatch 1 (by simp [Node]),
    hmatch b (by simp [Node]), hmatch 4 (by simp [Node])]

theorem equality_on_support {μ : Measure X} [IsProbabilityMeasure μ] {z : X × X → ℝ}
    (hz : Continuous z) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ p, g (z p) ≤ f (z p)) (he : energy μ z g = energy μ z f)
    {x y : X} (hx : x ∈ μ.support) (hy : y ∈ μ.support) :
    g (z (x, y)) = f (z (x, y)) := by
  have hae : (fun p => g (z p)) =ᵐ[μ.prod μ] (fun p => f (z p)) :=
    (integral_eq_iff_of_ae_le (compact_integrable (hg.comp hz))
      (compact_integrable (hf.comp hz)) (.of_forall hle)).mp he
  exact Measure.support_subset_of_isClosed (isClosed_eq (hg.comp hz) (hf.comp hz)) hae
    (support_pair hx hy)

end Measure

section Rigidity
/-- A nonnegative expansion with the sixth coefficient omitted and strict contact gap. -/
def Minorant (f : ℝ → ℝ) : Prop :=
  ∃ (d : ℝ) (c : ℕ → ℝ), (∀ k ∈ band, 0 ≤ c k) ∧
    (∀ t, Node t → f t = series band d c t) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 4, ¬Node t → series band d c t < f t

/-- The second polynomial is required to match only at the five nodes. -/
def SecondInterpolation (f : ℝ → ℝ) : Prop :=
  ∃ d u v w r : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < r ∧
    ∀ t, Node t → f t = newton d u v w r t

theorem minorant_of_remainder {f : ℝ → ℝ} {d : ℝ} {c : ℕ → ℝ}
    (hc : ∀ k ∈ band, 0 ≤ c k) (hm : ∀ t, Node t → f t = series band d c t)
    (hr : ∀ t ∈ Set.Icc (0 : ℝ) 4, ¬Node t →
      ∃ v : ℝ, v < 0 ∧ f t - series band d c t = v * Q t) : Minorant f := by
  refine ⟨d, c, hc, hm, ?_⟩
  intro t ht hn
  obtain ⟨v, hv, he⟩ := hr t ht hn
  exact sub_pos.mp (he.symm ▸ mul_pos_of_neg_of_neg hv (Q_neg ht hn) :
    0 < f t - series band d c t)

theorem positive_series {f : ℝ → ℝ} (ht : SecondInterpolation f) :
    ∃ (d : ℝ) (c : ℕ → ℝ), (∀ k ∈ low, 0 < c k) ∧
      ∀ t, Node t → f t = series low d c t := by
  obtain ⟨d, u, v, w, r, hu, hv, hw, hr, hm⟩ := ht
  refine ⟨newtonMean d u v w r, newtonCoeffs u v w r, newton_positive hu hv hw hr, ?_⟩
  intro t hn
  rw [hm t hn, newton_series]

variable {X : Type*} [MeasurableSpace X]

def uniform (s : Finset X) : Measure X :=
  ∑ x ∈ s, ENNReal.ofReal (1 / 60 : ℝ) • Measure.dirac x

def Minimizes (μ : Measure X) (z : X × X → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ν : Measure X, IsProbabilityMeasure ν → energy μ z f ≤ energy ν z f

variable [TopologicalSpace X]

def Uniform60 (μ : Measure X) : Prop :=
  ∃ s : Finset X, (s : Set X) = μ.support ∧ s.card = 60 ∧
    (∀ x ∈ s, μ.real {x} = 1 / 60) ∧ μ = uniform s

theorem mass_on_finset [MeasurableSingletonClass X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : ∀ x ∈ μ.support, μ.real {x} = 1 / 60) (s : Finset X)
    (hs : (s : Set X) ⊆ μ.support) : μ.real (s : Set X) = (s.card : ℝ) * (1 / 60) := by
  rw [← sum_measureReal_singleton]
  calc
    _ = ∑ _x ∈ s, (1 / 60 : ℝ) := Finset.sum_congr rfl fun x hx => hm x (hs hx)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem uniform_of_masses [MeasurableSingletonClass X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hm : ∀ x ∈ μ.support, μ.real {x} = 1 / 60) :
    Uniform60 μ := by
  classical
  have hf : μ.support.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf 61
    have hle : μ.real (s : Set X) ≤ 1 := measureReal_le_one
    rw [mass_on_finset hm s hs, hc] at hle
    norm_num at hle
  let s := hf.toFinset
  have hs : (s : Set X) = μ.support := hf.coe_toFinset
  have hae : ∀ᵐ x ∂μ, x ∈ s := by
    change ∀ᵐ x ∂μ, x ∈ (s : Set X)
    rw [hs]
    exact ae_support μ
  have htotal : μ.real (s : Set X) = 1 := by
    have hfull : μ (s : Set X) = 1 :=
      (mem_ae_iff_prob_eq_one s.measurableSet).mp hae
    rw [measureReal_def, hfull, ENNReal.toReal_one]
  have hc : (s.card : ℝ) = 60 := by
    rw [mass_on_finset hm s hs.subset] at htotal
    linarith
  refine ⟨s, hs, by exact_mod_cast hc, fun x hx => hm x (hs.subset hx), ?_⟩
  refine (Measure.ae_mem_finset_iff.mp hae).trans (Finset.sum_congr rfl ?_)
  intro x hx
  have hw := hm x (hs.subset hx)
  rw [← ofReal_measureReal (μ := μ) (s := {x}), hw]

theorem row_B_mass [MeasurableSingletonClass X] [SecondCountableTopology X]
    {μ : Measure X} {z : X × X → ℝ} (hdiag : ∀ x y, z (x, y) = 4 ↔ x = y)
    (hc : Contact μ z) {x : X} (hx : x ∈ μ.support) :
    row μ z B x = 60 * μ.real {x} := by
  classical
  calc
    _ = ∫ y, ({x} : Set X).indicator (fun _ => (60 : ℝ)) y ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_support μ] with y hy
      by_cases hxy : y = x
      · subst y
        simp [(hdiag x x).mpr rfl, B_four]
      · have hne : z (x, y) ≠ 4 := fun h => hxy ((hdiag x y).mp h).symm
        simp [B_off_diagonal (hc x hx y hy) hne, hxy]
    _ = _ := by
      rw [integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul, mul_comm]

variable [CompactSpace X] [OpensMeasurableSpace X]

theorem bound_and_contact [SecondCountableTopology X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : X × X → ℝ} {f : ℝ → ℝ}
    (hz : Continuous z) (hrange : ∀ p, z p ∈ Set.Icc (0 : ℝ) 4)
    (hν : Reference ν z) (ha : ∀ k ∈ band, Addition z k)
    (hf : Continuous f) (hfirst : Minorant f) :
    energy ν z f ≤ energy μ z f ∧ (energy μ z f ≤ energy ν z f → Contact μ z) := by
  obtain ⟨d, c, hc, hm, hstrict⟩ := hfirst
  have hνf := reference_interpolation hz hν hf (Finset.Subset.refl band) hm
  have hle : ∀ p, series band d c (z p) ≤ f (z p) := by
    intro p
    by_cases h : Node (z p)
    · exact (hm _ h).symm.le
    · exact (hstrict _ (hrange p) h).le
  have hcont := continuous_series band d c
  have hl : energy ν z f ≤ energy μ z (series band d c) := by
    rw [hνf, energy_series μ hz]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k hk =>
      mul_nonneg (hc k hk) (moment_nonneg μ (ha k hk)))
  have hu : energy μ z (series band d c) ≤ energy μ z f :=
    integral_mono (compact_integrable (hcont.comp hz)) (compact_integrable (hf.comp hz)) hle
  refine ⟨hl.trans hu, ?_⟩
  intro he x hx y hy
  have heq := equality_on_support hz hf hcont hle (le_antisymm hu (he.trans hl)) hx hy
  by_contra hn
  exact (hstrict _ (hrange (x, y)) hn).ne heq

theorem low_moments [SecondCountableTopology X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : X × X → ℝ} {f : ℝ → ℝ}
    (hz : Continuous z) (hν : Reference ν z) (ha : ∀ k ∈ low, Addition z k)
    (hf : Continuous f) (ht : SecondInterpolation f) (hc : Contact μ z)
    (he : energy μ z f = energy ν z f) : ∀ k ∈ low, energy μ z (W k) = 0 := by
  obtain ⟨d, c, hp, hm⟩ := positive_series ht
  have hνf := reference_interpolation hz hν hf low_subset_band hm
  have hzero : (∑ k ∈ low, c k * energy μ z (W k)) = 0 := by
    rw [energy_congr hc hm, energy_series μ hz, hνf] at he
    exact add_left_cancel (he.trans (add_zero d).symm)
  have hnoneg : ∀ k ∈ low, 0 ≤ c k * energy μ z (W k) :=
    fun k hk => mul_nonneg (hp k hk).le (moment_nonneg μ (ha k hk))
  intro k hk
  exact (mul_eq_zero_iff_left (hp k hk).ne').mp
    ((Finset.sum_eq_zero_iff_of_nonneg hnoneg).mp hzero k hk)

theorem fifth_moment [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z : X × X → ℝ} (hz : Continuous z) (hc : Contact μ z)
    (hzero : ∀ k ∈ low, energy μ z (W k) = 0) : energy μ z (W 5) = 0 := by
  rw [energy_congr hc (fun _ ht => fifth_on_nodes ht), energy_series μ hz,
    Finset.sum_eq_zero, add_zero]
  intro k hk
  rw [hzero k hk, mul_zero]

theorem row_B_one {μ : Measure X} [IsProbabilityMeasure μ] {z : X × X → ℝ}
    (hz : Continuous z) (ha : ∀ k ∈ low, Addition z k)
    (hzero : ∀ k ∈ low, energy μ z (W k) = 0) (x : X) : row μ z B x = 1 := by
  rw [B_series, row_series μ hz, Finset.sum_eq_zero, add_zero]
  intro k hk
  rw [row_zero (ha k hk) (hzero k hk), mul_zero]

theorem weights [MeasurableSingletonClass X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] {z : X × X → ℝ}
    (hz : Continuous z) (hdiag : ∀ x y, z (x, y) = 4 ↔ x = y)
    (ha : ∀ k ∈ low, Addition z k) (hc : Contact μ z)
    (hzero : ∀ k ∈ low, energy μ z (W k) = 0) : Uniform60 μ := by
  apply uniform_of_masses
  intro x hx
  have h := (row_B_mass hdiag hc hx).symm.trans (row_B_one hz ha hzero x)
  linarith

variable [SecondCountableTopology X]

theorem reference_minimizes {ν : Measure X} [IsProbabilityMeasure ν]
    {z : X × X → ℝ} {f : ℝ → ℝ}
    (hz : Continuous z) (hrange : ∀ p, z p ∈ Set.Icc (0 : ℝ) 4)
    (hν : Reference ν z) (ha : ∀ k ∈ band, Addition z k)
    (hf : Continuous f) (hfirst : Minorant f) : Minimizes ν z f := by
  intro μ hμ
  exact (bound_and_contact (μ := μ) hz hrange hν ha hf hfirst).1

theorem equality_rigidity [MeasurableSingletonClass X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : X × X → ℝ} {f : ℝ → ℝ}
    (hz : Continuous z) (hrange : ∀ p, z p ∈ Set.Icc (0 : ℝ) 4)
    (hdiag : ∀ x y, z (x, y) = 4 ↔ x = y)
    (hν : Reference ν z) (ha : ∀ k ∈ band, Addition z k)
    (hf : Continuous f) (hfirst : Minorant f) (ht : SecondInterpolation f)
    (he : energy μ z f ≤ energy ν z f) :
    energy μ z f = energy ν z f ∧ Contact μ z ∧ Uniform60 μ ∧
    ∀ k ∈ insert 5 low, energy μ z (W k) = 0 ∧ ∀ x, row μ z (W k) x = 0 := by
  obtain ⟨hle, hcontact⟩ := bound_and_contact (μ := μ) hz hrange hν ha hf hfirst
  have heq := le_antisymm he hle
  have hc := hcontact he
  have ha₄ : ∀ k ∈ low, Addition z k := fun k hk => ha k (low_subset_band hk)
  have hzero := low_moments hz hν ha₄ hf ht hc heq
  refine ⟨heq, hc, weights hz hdiag ha₄ hc hzero, ?_⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · have h₅ := fifth_moment hz hc hzero
    exact ⟨h₅, row_zero (ha 5 (by decide)) h₅⟩
  · exact ⟨hzero k hk, row_zero (ha₄ k hk) (hzero k hk)⟩

end Rigidity

/-- The four normalized ordinates are (g(t) - g(0)) / t for t = a, 1, b, 4. -/
def stepTwo (u v : ℝ) : ℝ := (v - u) / (1 - a)

def stepThree (u v w : ℝ) : ℝ := (w - (b + 1) * v + b * u) / (4 - a)

def stepFour (u v w r : ℝ) : ℝ := (r - 3 * w - 3 * u + 5 * v) / 15

theorem newton_factored (d u v w r t : ℝ) :
    newton d u v w r t =
      d + t * (u + v * (t - a) + w * ((t - a) * (t - 1)) +
        r * ((t - a) * (t - 1) * (t - b))) := by
  unfold newton
  ring

theorem interpolate (g : ℝ → ℝ) (d u v w r : ℝ) (h₀ : g 0 = d) (ha : g a = d + a * u)
    (h₁ : g 1 = d + v) (hb : g b = d + b * w) (h₄ : g 4 = d + 4 * r) :
    ∀ t, Node t → g t =
      newton d u (stepTwo u v) (stepThree u v w) (stepFour u v w r) t := by
  have hlt := node_order.2.1
  have h₂ : stepTwo u v * (1 - a) = v - u := div_mul_cancel₀ _ (by linarith)
  have h₃ : stepThree u v w * (4 - a) = w - (b + 1) * v + b * u :=
    div_mul_cancel₀ _ (by linarith)
  have h₅ : stepFour u v w r * 15 = r - 3 * w - 3 * u + 5 * v :=
    div_mul_cancel₀ _ (by norm_num)
  intro t hn
  rw [newton_factored]
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · simp [h₀]
  · simp [ha]
  · rw [h₁, h₂]
    ring
  · have he : (b - a) * (b - 1) = 4 - a := by
      nlinarith only [node_product, node_sum,
        show b ^ 2 - 3 * b + 1 = 0 by rw [quadratic]; simp]
    have he' : stepTwo u v * (b - a) = (b + 1) * (v - u) := by
      rw [← h₂, show b - a = (b + 1) * (1 - a) by nlinarith only [node_product]]
      ring
    rw [hb, he, h₃, he']
    ring
  · have he : (4 - a) * (4 - 1) * (4 - b) = 15 := by nlinarith only [node_sum, node_product]
    have he' : stepTwo u v * (4 - a) = (3 * b - 2) * (v - u) := by
      rw [← h₂, show 4 - a = (3 * b - 2) * (1 - a) by nlinarith only [node_sum, node_product]]
      ring
    have he'' : stepThree u v w * ((4 - a) * (4 - 1)) =
        3 * (w - (b + 1) * v + b * u) := by rw [← mul_assoc, h₃]; ring
    rw [h₄, he, h₅, he', he'']
    ring

theorem five_node_interpolation (g : ℝ → ℝ) :
    ∃ (d : ℝ) (c : ℕ → ℝ), ∀ t, Node t → g t = series low d c t := by
  obtain ⟨ha, _, hb, _⟩ := node_order
  have hb' : 0 < b := by linarith
  have hm := interpolate g (g 0) ((g a - g 0) / a) (g 1 - g 0) ((g b - g 0) / b)
    ((g 4 - g 0) / 4) rfl
    (by rw [mul_div_cancel₀ _ ha.ne']; ring)
    (by ring) (by rw [mul_div_cancel₀ _ hb'.ne']; ring) (by ring)
  simp_rw [newton_series] at hm
  exact ⟨_, _, hm⟩

theorem b_cube_bounds : b + 1 < b ^ 3 ∧ 3 * b ^ 3 < 4 ^ 3 := by
  have hb := node_order.2.2.1
  have hsq : b ^ 2 - 3 * b + 1 = 0 := by rw [quadratic]; simp
  have he : b ^ 3 = 8 * b - 3 := by
    nlinarith only [hsq, congrArg (fun t : ℝ => b * t) hsq]
  have hlt : b < 8 / 3 := by nlinarith only [hsq, sq_nonneg (b - 8 / 3)]
  rw [he]
  constructor <;> linarith

theorem power_ordinate_bounds {s : ℝ} (hs : 3 ≤ s) :
    0 < a ^ s ∧ a ^ s < 1 ∧ b + 1 < b ^ s ∧ 3 * b ^ s < (4 : ℝ) ^ s := by
  obtain ⟨ha, ha', hb, hb'⟩ := node_order
  have hb₀ : 0 < b := by linarith
  have hnat : ((3 : ℕ) : ℝ) ≤ s := by simpa using hs
  have hm := Real.rpow_le_rpow_of_exponent_le hb.le hnat
  rw [Real.rpow_natCast] at hm
  refine ⟨Real.rpow_pos_of_pos ha _, Real.rpow_lt_one ha.le ha' (by linarith),
    b_cube_bounds.1.trans_le hm, ?_⟩
  have hd := Real.rpow_le_rpow_of_exponent_le ((one_le_div hb₀).mpr hb'.le) hnat
  rw [Real.rpow_natCast, div_pow, Real.div_rpow (by norm_num) hb₀.le] at hd
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hb₀ s)).mp
    (((lt_div_iff₀ (pow_pos hb₀ 3)).mpr b_cube_bounds.2).trans_le hd)

/-- The second interpolation requires no analytic divided-difference input for powers. -/
theorem power_second {q : ℝ} (hq : 4 ≤ q) : SecondInterpolation (fun t => t ^ q) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := power_ordinate_bounds (s := q - 1) (by linarith)
  obtain ⟨ha, ha', hb, _⟩ := node_order
  have hb₀ : 0 < b := by linarith
  have he : ∀ t : ℝ, 0 < t → t ^ q = 0 + t * t ^ (q - 1) := by
    intro t ht
    rw [Real.rpow_sub_one ht.ne', mul_div_cancel₀ _ ht.ne', zero_add]
  let u := a ^ (q - 1)
  let w := b ^ (q - 1)
  let r := (4 : ℝ) ^ (q - 1)
  refine ⟨0, u, stepTwo u 1, stepThree u 1 w, stepFour u 1 w r, h₀,
    div_pos (sub_pos.mpr h₁) (sub_pos.mpr ha'), ?_, ?_, ?_⟩
  · apply div_pos _ (by linarith : 0 < 4 - a)
    change 0 < b ^ (q - 1) - (b + 1) * 1 + b * a ^ (q - 1)
    linarith only [h₂, mul_pos hb₀ h₀]
  · apply div_pos _ (by norm_num : (0 : ℝ) < 15)
    change 0 < (4 : ℝ) ^ (q - 1) - 3 * b ^ (q - 1) - 3 * a ^ (q - 1) + 5 * 1
    linarith only [h₁, h₃]
  · exact interpolate (fun t => t ^ q) 0 u 1 w r (Real.zero_rpow (by linarith))
      (he a ha) (by simp) (he b hb₀) (he 4 (by norm_num))

section PowerMeasures

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

theorem recover_profile {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {z : X × X → ℝ} (hz : Continuous z) (hν : Reference ν z)
    (hc : Contact μ z) (hzero : ∀ k ∈ low, ∀ x, row μ z (W k) x = 0) :
    Reference μ z := by
  intro x hx g hg
  obtain ⟨d, c, hm⟩ := five_node_interpolation g
  have hd := reference_interpolation hz hν hg low_subset_band hm
  rw [reference_energy hz hν hg] at hd
  have he : row μ z g x = row μ z (series low d c) x := by
    apply integral_congr_ae
    filter_upwards [ae_support μ] with y hy
    exact hm _ (hc x hx y hy)
  rw [he, row_series μ hz, hd, Finset.sum_eq_zero, add_zero]
  intro k hk
  rw [hzero k hk x, mul_zero]

theorem minimizes_iff_reference [MeasurableSingletonClass X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : X × X → ℝ} {f : ℝ → ℝ}
    (hz : Continuous z) (hrange : ∀ p, z p ∈ Set.Icc (0 : ℝ) 4)
    (hdiag : ∀ x y, z (x, y) = 4 ↔ x = y)
    (hν : Reference ν z) (ha : ∀ k ∈ band, Addition z k)
    (hf : Continuous f) (hfirst : Minorant f) (ht : SecondInterpolation f) :
    Minimizes μ z f ↔ Reference μ z := by
  constructor
  · intro hmin
    obtain ⟨_, hc, _, hzero⟩ := equality_rigidity hz hrange hdiag hν ha hf hfirst ht
      (hmin ν inferInstance)
    exact recover_profile hz hν hc fun k hk => (hzero k (Finset.mem_insert_of_mem hk)).2
  · intro hμ
    exact reference_minimizes hz hrange hμ ha hf hfirst

theorem power_rigidity [MeasurableSingletonClass X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : X × X → ℝ} {p : ℝ}
    (hz : Continuous z) (hrange : ∀ r, z r ∈ Set.Icc (0 : ℝ) 4)
    (hdiag : ∀ x y, z (x, y) = 4 ↔ x = y)
    (hν : Reference ν z) (ha : ∀ k ∈ band, Addition z k)
    (hp : p ∈ Set.Ioo (8 : ℝ) 10) (hfirst : Minorant (fun t => t ^ (p / 2)))
    (hmin : Minimizes μ z (fun t => t ^ (p / 2))) :
    Contact μ z ∧ Uniform60 μ ∧ Reference μ z ∧
      ∀ k ∈ insert 5 low, energy μ z (W k) = 0 ∧ ∀ x, row μ z (W k) x = 0 := by
  have hq : 4 ≤ p / 2 := by linarith [hp.1]
  have hf := Real.continuous_rpow_const (show 0 ≤ p / 2 by linarith)
  obtain ⟨_, hc, hu, he⟩ := equality_rigidity hz hrange hdiag hν ha hf hfirst
    (power_second hq) (hmin ν inferInstance)
  exact ⟨hc, hu, recover_profile hz hν hc (fun k hk =>
    (he k (Finset.mem_insert_of_mem hk)).2), he⟩

end PowerMeasures

section Orbit

variable {X : Type*} [MeasurableSpace X]

/-- Unweighted zonal design equations on the actual finite support. -/
def Design (z : X × X → ℝ) (s : Finset X) : Prop :=
  ∀ k ∈ insert 5 low, ∀ x, (∑ y ∈ s, W k (z (x, y))) = 0

theorem integral_uniform [MeasurableSingletonClass X] (s : Finset X) (g : X → ℝ) :
    (∫ y, g y ∂(uniform s)) = (1 / 60 : ℝ) * ∑ y ∈ s, g y := by
  have hi : ∀ y ∈ s, Integrable g (ENNReal.ofReal (1 / 60 : ℝ) • Measure.dirac y) :=
    fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold uniform
  rw [integral_finsetSum_measure hi, Finset.mul_sum]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by norm_num :
    (0 : ℝ) ≤ 1 / 60), smul_eq_mul]

theorem map_uniform (s : Finset X) (T : X ↪ X) (hT : Measurable T) :
    (uniform s).map T = uniform (s.map T) := by
  unfold uniform
  rw [Finset.sum_map, ← Measure.mapₗ_apply_of_measurable hT, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.mapₗ_apply_of_measurable hT, Measure.map_smul _ hT.aemeasurable,
    Measure.map_dirac' hT]

theorem finite_design [TopologicalSpace X] [MeasurableSingletonClass X] {μ : Measure X}
    {z : X × X → ℝ} (hu : Uniform60 μ)
    (hzero : ∀ k ∈ insert 5 low, ∀ x, row μ z (W k) x = 0) :
    ∃ s : Finset X, μ = uniform s ∧ s.card = 60 ∧ Design z s := by
  obtain ⟨s, _, hc, _, he⟩ := hu
  refine ⟨s, he, hc, ?_⟩
  intro k hk x
  have h := hzero k hk x
  rw [row, he, integral_uniform] at h
  exact (mul_eq_zero_iff_left (show (1 / 60 : ℝ) ≠ 0 by norm_num)).mp h

variable [TopologicalSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

theorem energy_map {ν : Measure X} [IsProbabilityMeasure ν] {z : X × X → ℝ}
    {f : ℝ → ℝ} (hz : Continuous z) (hf : Continuous f) (T : X → X) (hT : Measurable T)
    (hpres : ∀ x y, z (T x, T y) = z (x, y)) :
    energy (ν.map T) z f = energy ν z f := by
  unfold energy
  have hs : StronglyMeasurable (fun r => f (z r)) := (hf.comp hz).stronglyMeasurable
  rw [Measure.map_prod_map ν ν hT hT,
    integral_map_of_stronglyMeasurable (hT.prodMap hT) hs]
  exact integral_congr_ae (.of_forall fun p => congrArg f (hpres p.1 p.2))

/-- The independent geometric input compares only finite, unweighted designs.
The conclusion concerns all probability measures, including initially diffuse competitors. -/
theorem power_minimizers [CompactSpace X] [MeasurableSingletonClass X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {z : X × X → ℝ} {p : ℝ} (hz : Continuous z) (hrange : ∀ r, z r ∈ Set.Icc (0 : ℝ) 4)
    (hdiag : ∀ x y, z (x, y) = 4 ↔ x = y)
    (hν : Reference ν z) (ha : ∀ k ∈ band, Addition z k)
    (hp : p ∈ Set.Ioo (8 : ℝ) 10) (hfirst : Minorant (fun t => t ^ (p / 2)))
    {G : Type*} (T : G → X ↪ X) (hmeas : ∀ g, Measurable (T g))
    (hpres : ∀ g x y, z (T g x, T g y) = z (x, y))
    (hclass : ∀ s t : Finset X, s.card = 60 → t.card = 60 → Design z s → Design z t →
      ∃ g, t = s.map (T g)) :
    Minimizes μ z (fun t => t ^ (p / 2)) ↔ ∃ g, μ = ν.map (T g) := by
  have hf := Real.continuous_rpow_const (show 0 ≤ p / 2 by linarith [hp.1])
  have hminν := reference_minimizes hz hrange hν ha hf hfirst
  constructor
  · intro hminμ
    obtain ⟨_, huν, _, heν⟩ := power_rigidity hz hrange hdiag hν ha hp hfirst hminν
    obtain ⟨_, huμ, _, heμ⟩ := power_rigidity hz hrange hdiag hν ha hp hfirst hminμ
    obtain ⟨s, hs, hcs, hds⟩ := finite_design (z := z) huν (fun k hk => (heν k hk).2)
    obtain ⟨t, ht, hct, hdt⟩ := finite_design (z := z) huμ (fun k hk => (heμ k hk).2)
    obtain ⟨g, hg⟩ := hclass s t hcs hct hds hdt
    exact ⟨g, by rw [ht, hs, hg, map_uniform s (T g) (hmeas g)]⟩
  · rintro ⟨g, hg⟩ ρ hρ
    rw [hg, energy_map hz hf (T g) (hmeas g) (hpres g)]
    exact hminν ρ hρ

end Orbit

end PFrame

#print axioms PFrame.a
#print axioms PFrame.b
#print axioms PFrame.Node
#print axioms PFrame.node_sum
#print axioms PFrame.node_product
#print axioms PFrame.node_order
#print axioms PFrame.quadratic
#print axioms PFrame.Q
#print axioms PFrame.Q_neg
#print axioms PFrame.W
#print axioms PFrame.continuous_W
#print axioms PFrame.low
#print axioms PFrame.band
#print axioms PFrame.low_subset_band
#print axioms PFrame.series
#print axioms PFrame.continuous_series
#print axioms PFrame.four
#print axioms PFrame.series_four
#print axioms PFrame.B
#print axioms PFrame.B_series
#print axioms PFrame.B_four
#print axioms PFrame.B_off_diagonal
#print axioms PFrame.fifth_identity
#print axioms PFrame.fifth_on_nodes
#print axioms PFrame.newton
#print axioms PFrame.newtonMean
#print axioms PFrame.newtonCoeffs
#print axioms PFrame.newton_series
#print axioms PFrame.newton_positive
#print axioms PFrame.profile
#print axioms PFrame.golden_values
#print axioms PFrame.profile_values
#print axioms PFrame.profile_band
#print axioms PFrame.energy
#print axioms PFrame.row
#print axioms PFrame.Contact
#print axioms PFrame.Reference
#print axioms PFrame.Addition
#print axioms PFrame.support_pair
#print axioms PFrame.ae_support
#print axioms PFrame.energy_congr
#print axioms PFrame.compact_integrable
#print axioms PFrame.integral_series
#print axioms PFrame.row_series
#print axioms PFrame.addition_energy
#print axioms PFrame.addition_means
#print axioms PFrame.moment_nonneg
#print axioms PFrame.row_zero
#print axioms PFrame.energy_series
#print axioms PFrame.reference_energy
#print axioms PFrame.reference_series
#print axioms PFrame.reference_interpolation
#print axioms PFrame.equality_on_support
#print axioms PFrame.Minorant
#print axioms PFrame.SecondInterpolation
#print axioms PFrame.minorant_of_remainder
#print axioms PFrame.positive_series
#print axioms PFrame.uniform
#print axioms PFrame.Minimizes
#print axioms PFrame.Uniform60
#print axioms PFrame.mass_on_finset
#print axioms PFrame.uniform_of_masses
#print axioms PFrame.row_B_mass
#print axioms PFrame.bound_and_contact
#print axioms PFrame.low_moments
#print axioms PFrame.fifth_moment
#print axioms PFrame.row_B_one
#print axioms PFrame.weights
#print axioms PFrame.reference_minimizes
#print axioms PFrame.equality_rigidity
#print axioms PFrame.stepTwo
#print axioms PFrame.stepThree
#print axioms PFrame.stepFour
#print axioms PFrame.newton_factored
#print axioms PFrame.interpolate
#print axioms PFrame.five_node_interpolation
#print axioms PFrame.b_cube_bounds
#print axioms PFrame.power_ordinate_bounds
#print axioms PFrame.power_second
#print axioms PFrame.recover_profile
#print axioms PFrame.minimizes_iff_reference
#print axioms PFrame.power_rigidity
#print axioms PFrame.Design
#print axioms PFrame.integral_uniform
#print axioms PFrame.map_uniform
#print axioms PFrame.finite_design
#print axioms PFrame.energy_map
#print axioms PFrame.power_minimizers
