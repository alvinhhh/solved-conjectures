import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A necessary rectangle inequality for any bivariate law admitting a TP₂
Lebesgue density. Use the mixed tail P(X ≤ x, Y > y), so two independent
draws transform the tail by squaring when taking (maximum X, minimum Y).
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PairedDensity

def mass (f : ℝ × ℝ → ℝ≥0∞) (A B : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x in A, ∫⁻ y in B, f (x,y)

def Density (f : ℝ × ℝ → ℝ≥0∞) : Prop :=
  Measurable f ∧ mass f univ univ = 1

def TP (f : ℝ × ℝ → ℝ≥0∞) : Prop :=
  ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' → f (x,y') * f (x',y) ≤ f (x,y) * f (x',y')

def tail (f : ℝ × ℝ → ℝ≥0∞) (x y : ℝ) : ℝ :=
  (mass f (Iic x) (Ioi y)).toReal

def increment (T : ℝ → ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  T b c - T a c - T b d + T a d

variable {f : ℝ × ℝ → ℝ≥0∞}

private theorem integrate_cross {p q : ℝ → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    (h : ∀ x y, x ≤ y → q x * p y ≤ p x * q y) (a b c : ℝ) :
    (∫⁻ x in Ioc a b, q x) * (∫⁻ y in Ioc b c, p y) ≤
    (∫⁻ x in Ioc a b, p x) * (∫⁻ y in Ioc b c, q y) := by
  rw [← lintegral_mul_const _ hq, ← lintegral_mul_const _ hp]
  apply setLIntegral_mono' measurableSet_Ioc
  intro x hx
  rw [← lintegral_const_mul _ hp, ← lintegral_const_mul _ hq]
  apply setLIntegral_mono' measurableSet_Ioc
  intro y hy
  exact h x y (hx.2.trans hy.1.le)

theorem rectangle (hf : Measurable f) (hp : TP f) (a b c u v w : ℝ) :
    mass f (Ioc a b) (Ioc v w) * mass f (Ioc b c) (Ioc u v) ≤
    mass f (Ioc a b) (Ioc u v) * mass f (Ioc b c) (Ioc v w) := by
  unfold mass
  refine integrate_cross hf.lintegral_prod_right' hf.lintegral_prod_right' ?_ a b c
  intro x x' hxx'
  have hrow (t : ℝ) : Measurable (fun y => f (t,y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [mul_comm]
  refine integrate_cross (hrow x) (hrow x') ?_ u v w
  intro y y' hyy'
  rw [mul_comm]
  exact hp x x' y y' hxx' hyy'

private theorem finite_mass (hd : Density f) (A B : Set ℝ) :
    mass f A B ≠ ∞ := by
  suffices mass f A B ≤ mass f univ univ by
    rw [hd.2] at this
    exact ne_of_lt (lt_of_le_of_lt this ENNReal.one_lt_top)
  unfold mass
  apply le_trans (lintegral_mono_set (subset_univ A))
  exact lintegral_mono (fun _ => lintegral_mono_set (subset_univ B))

private theorem split_left (hd : Density f) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    tail f b c = tail f a c + (mass f (Ioc a b) (Ioi c)).toReal := by
  have dis : Disjoint (Iic a) (Ioc a b) :=
    disjoint_left.mpr fun _ h k => (not_lt_of_ge h) k.1
  have eq : mass f (Iic b) (Ioi c) =
      mass f (Iic a) (Ioi c) + mass f (Ioc a b) (Ioi c) := by
    unfold mass
    rw [← Iic_union_Ioc_eq_Iic hab, lintegral_union measurableSet_Ioc dis]
  unfold tail
  rw [eq, ENNReal.toReal_add (finite_mass hd _ _) (finite_mass hd _ _)]

theorem mass_increment (hd : Density f) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    increment (tail f) a b c d = (mass f (Ioc a b) (Ioc c d)).toReal := by
  have dis : Disjoint (Ioc c d) (Ioi d) :=
    disjoint_left.mpr fun _ h k => (not_lt_of_ge h.2) k
  have eq : mass f (Ioc a b) (Ioi c) =
      mass f (Ioc a b) (Ioc c d) + mass f (Ioc a b) (Ioi d) := by
    have add (x : ℝ) :
        (∫⁻ y in Ioi c, f (x,y)) = (∫⁻ y in Ioc c d, f (x,y)) + ∫⁻ y in Ioi d, f (x,y) := by
      rw [← Ioc_union_Ioi_eq_Ioi hcd, lintegral_union measurableSet_Ioi dis]
    unfold mass
    simp_rw [add]
    exact lintegral_add_left hd.1.lintegral_prod_right' _
  unfold increment
  rw [split_left hd hab c, split_left hd hab d, eq,
    ENNReal.toReal_add (finite_mass hd _ _) (finite_mass hd _ _)]
  ring

theorem increment_inequality (hd : Density f) (hp : TP f) {a b c u v w : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (huv : u ≤ v) (hvw : v ≤ w) :
    increment (tail f) a b v w * increment (tail f) b c u v ≤
    increment (tail f) a b u v * increment (tail f) b c v w := by
  rw [mass_increment hd hab hvw, mass_increment hd hbc huv, mass_increment hd hab huv,
    mass_increment hd hbc hvw, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (finite_mass hd _ _) (finite_mass hd _ _))
    (rectangle hd.1 hp a b c u v w)

#print axioms mass
#print axioms Density
#print axioms TP
#print axioms tail
#print axioms increment
#print axioms rectangle
#print axioms mass_increment
#print axioms increment_inequality
end PairedDensity
