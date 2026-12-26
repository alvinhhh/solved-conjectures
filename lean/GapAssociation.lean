import GapScalar
import GapNested
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Two inclusion events in the output law. Conditional on the input,
the coordinate events are nested. The ratio argument below controls
their conditional intersections after averaging over the input. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
namespace PositiveGap
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mass (w : Finset ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ T, if A ⊆ T then w T else 0

theorem mass_single (w : Finset ι → ℝ) (i : ι) :
    mass w {i} = ∑ T, if i ∈ T then w T else 0 := by
  simp only [mass, singleton_subset_iff]

theorem mass_empty (w : Finset ι → ℝ) : mass w ∅ = ∑ T, w T := by
  simp only [mass, empty_subset, ite_true]

theorem mass_anti {w : Finset ι → ℝ} (hw : ∀ T, 0 ≤ w T) {A B : Finset ι}
    (h : A ⊆ B) : mass w B ≤ mass w A := by
  apply sum_le_sum
  intro T _
  by_cases ht : B ⊆ T
  · simp only [ite_eq_left ht, ite_eq_left (h.trans ht), le_refl]
  · rw [ite_eq_right ht]
    split
    · exact hw _
    · exact le_rfl

/-- The common-threshold law has joint probability at least any
common lower bound for the marginal probabilities on a nonempty set. -/
theorem mass_lower {w : Finset ι → ℝ} (hw : ∀ T, 0 ≤ w T) {v : ι → ℝ}
    (hm : ∀ i, (∑ T, if i ∈ T then w T else 0) = v i)
    (hp : ∀ i j, (∑ T, if i ∈ T ∧ j ∈ T then w T else 0) = min (v i) (v j))
    {A : Finset ι} (hA : A.Nonempty) {a : ℝ} (ha : ∀ i ∈ A, a ≤ v i) :
    a ≤ mass w A := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image A v hA
  refine (ha i hi).trans ?_
  rw [← hm i]
  apply sum_le_sum
  intro T _
  by_cases ht : i ∈ T
  · rw [ite_eq_left ht]
    by_cases hsub : A ⊆ T
    · exact le_of_eq (ite_eq_left hsub).symm
    rw [ite_eq_right hsub]
    by_contra! hpos
    obtain ⟨j,hj,hjt⟩ := not_subset.mp hsub
    have hlt : (∑ U, if i ∈ U ∧ j ∈ U then w U else 0) <
        ∑ U, if i ∈ U then w U else 0 := by
      apply sum_lt_sum
      · intro U _
        by_cases hiu : i ∈ U
        · rw [ite_eq_left hiu]
          split
          · exact le_rfl
          · exact hw _
        · simp [hiu]
      · refine ⟨T, mem_univ _, ?_⟩
        simp only [ht, hjt, and_false, ite_false, ite_true]
        exact hpos
    rw [hp, hm, min_eq_left (hmin j hj)] at hlt
    exact lt_irrefl _ hlt
  rw [ite_eq_right ht]
  split
  · exact hw _
  · exact le_rfl

private theorem chord {p q l h z x y : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ 1) (hord : l < p*q) (hlo : l ≤ x) (hhi : x ≤ h)
    (hmin : min x z ≤ y) (hbal : p*h + (1-p)*l = p)
    (hfloor : p*q ≤ p * min h z + (1-p)*l) :
    (p*q-l)*x + (1-q)*p*l ≤ (p-l)*y := by
  have hpl : l < p := lt_of_lt_of_le hord (mul_le_of_le_one_right hp hq)
  have hhl := hlo.trans hhi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr hpl.le))
  rcases le_total x z with hx | hx
  · rw [min_eq_left hx]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) hp) (sub_nonneg.mpr hlo)]
  · rw [min_eq_right hx]
    have hz : p*q ≤ p*z + (1-p)*l :=
      hfloor.trans (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hp) _)
    linarith only [mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hord.le),
      mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hhl),
      congrArg (fun t : ℝ => t * (l - z)) hbal]

variable {Ω : Type*} [Fintype Ω]

/-- X is the conditional inclusion probability of the first set, and
Y that of the union. Only the two minimum marginals are needed. -/
theorem aggregate {d p q : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1/4)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hpq : p ≤ q) (hqv : q * (1-q) ≤ d)
    (w X Y : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hlo : ∀ i, low d p ≤ X i) (hhi : ∀ i, X i ≤ high d p)
    (hmin : ∀ i, min (X i) (low d q) ≤ Y i)
    (havg : ∑ i, w i * X i ≤ p) :
    (∑ i, w i * X i) * q ≤ ∑ i, w i * Y i := by
  have hh := low_mono hd hd1 hp hq hpq
  by_cases h : low d p < p*q
  · have hpt (i : Ω) := chord hp.1 hq.2 h (hlo i) (hhi i) (hmin i)
      (balance hd hd1 hp) (pair_floor hd hd1 hp hq hpq hqv)
    have hh' : low d p < p := lt_of_lt_of_le h (mul_le_of_le_one_right hp.1 hq.2)
    have hs : (p*q-low d p) * (∑ i, w i * X i) +
        (∑ i, w i) * ((1-q)*p*low d p) ≤ (p-low d p) * (∑ i, w i * Y i) := by
      rw [mul_sum, sum_mul, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm _ (w i), ← mul_add, mul_left_comm _ (w i)]
      exact mul_le_mul_of_nonneg_left (hpt i) (hw i)
    rw [ht, one_mul] at hs
    have hn := (low_bounds hd hd1 hp).1
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hh')
    linarith only [hs, mul_le_mul_of_nonneg_left havg (mul_nonneg (sub_nonneg.mpr hq.2) hn)]
  · refine (mul_le_mul_of_nonneg_right havg hq.1).trans ((le_of_not_gt h).trans ?_)
    calc
      low d p = (∑ i, w i) * low d p := by rw [ht, one_mul]
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((le_min (hlo i) hh).trans (hmin i)) (hw i)

#print axioms mass_single
#print axioms mass_empty
#print axioms mass_anti
#print axioms mass_lower
#print axioms aggregate
end PositiveGap
