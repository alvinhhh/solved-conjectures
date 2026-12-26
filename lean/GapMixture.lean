import GapAssociation

/-! An explicit mixture of nested conditional distributions. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

noncomputable section
namespace PositiveGap
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Valid (w : Finset ι → ℝ) : Prop :=
  (∀ T, 0 ≤ w T) ∧ ∑ T, w T = 1

def value (w f : Finset ι → ℝ) : ℝ := ∑ T, w T * f T

def Positive (u : Finset ι → ℝ) : Prop :=
  ∀ A B, mass u A * mass u B ≤ mass u (A ∪ B)

theorem mass_nonneg {w : Finset ι → ℝ} (hw : Valid w) (A : Finset ι) :
    0 ≤ mass w A := by
  apply sum_nonneg
  intro T _
  split
  · exact hw.1 T
  · exact le_rfl

theorem marginal_bounds {w : Finset ι → ℝ} (hw : Valid w) (i : ι) :
    0 ≤ mass w {i} ∧ mass w {i} ≤ 1 := by
  refine ⟨mass_nonneg hw _, ?_⟩
  simpa only [mass_empty, hw.2] using mass_anti hw.1 (empty_subset ({i} : Finset ι))

def threshold (p : ι → ℝ) (d : ℝ) (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then high d (p i) else low d (p i)

def mix (w : Finset ι → ℝ) (k : Finset ι → Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ S, w S * k S T

variable {w : Finset ι → ℝ} {k : Finset ι → Finset ι → ℝ}

omit [DecidableEq ι] in
theorem mix_valid (hw : Valid w) (hk : ∀ S, Valid (k S)) : Valid (mix w k) := by
  refine ⟨fun T => sum_nonneg (fun S _ => mul_nonneg (hw.1 S) ((hk S).1 T)), ?_⟩
  unfold mix
  rw [sum_comm]
  calc
    _ = ∑ S, w S := by
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_sum, (hk S).2, mul_one]
    _ = 1 := hw.2

theorem mix_mass (w : Finset ι → ℝ) (k : Finset ι → Finset ι → ℝ) (A : Finset ι) :
    mass (mix w k) A = ∑ S, w S * mass (k S) A := by
  calc
    _ = ∑ T, ∑ S, w S * (if A ⊆ T then k S T else 0) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases h : A ⊆ T <;> simp [mix, h]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun S _ => (mul_sum _ _ _).symm

theorem mix_marginal {p : ι → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1 / 4) (hw : Valid w)
    (hm : ∀ i, mass w {i} = p i)
    (hk : ∀ S i, mass (k S) {i} = threshold p d S i) (i : ι) :
    mass (mix w k) {i} = p i := by
  have hp := marginal_bounds hw i
  rw [hm] at hp
  calc
    _ = (mass w {i}) * high d (p i) +
        ((∑ S, w S) - mass w {i}) * low d (p i) := by
      rw [mix_mass, mass_single w, ← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      rw [hk]
      by_cases h : i ∈ S <;> simp [threshold, h]
    _ = p i := by rw [hm, hw.2, balance hd hd1 hp]

omit [DecidableEq ι] in
theorem mix_value (w : Finset ι → ℝ) (k : Finset ι → Finset ι → ℝ)
    (f : Finset ι → ℝ) :
    value (mix w k) f = ∑ S, w S * value (k S) f := by
  simp only [value, mix, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem mix_dominates {c : ℝ} (hw : Valid w) (hk : ∀ S, Valid (k S))
    (hc : ∀ S, c ≤ mass (k S) S)
    (f : Finset ι → ℝ) (hf : Monotone f) (hn : ∀ T, 0 ≤ f T) :
    c * value w f ≤ value (mix w k) f := by
  rw [mix_value, value, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hw.1 S)
  refine (mul_le_mul_of_nonneg_right (hc S) (hn S)).trans ?_
  rw [mass, sum_mul]
  refine sum_le_sum fun T _ => ?_
  by_cases h : S ⊆ T
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (hf h) ((hk S).1 T)
  rw [ite_eq_right h, zero_mul]
  exact mul_nonneg ((hk S).1 T) (hn T)

#print axioms Valid
#print axioms value
#print axioms Positive
#print axioms mass_nonneg
#print axioms marginal_bounds
#print axioms threshold
#print axioms mix
#print axioms mix_valid
#print axioms mix_mass
#print axioms mix_marginal
#print axioms mix_value
#print axioms mix_dominates
end PositiveGap
